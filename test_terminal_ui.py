import io
import unittest

from terminal_ui import BRAND_NAME, View, pixel_mark, safe, wordmark


class ViewTests(unittest.TestCase):
    def test_render_prioritizes_gaps_and_keeps_lines_readable(self):
        out = io.StringIO()
        props = []
        for status in ("supported_in_input", "contradicted_in_input"):
            props.append({"status": status, "property": "Withdrawal rule", "why": "Test rationale",
                          "assumptions": ["Test assumption."],
                          "evidence": [{"file": "spec.md", "line": 1}]})
        View(out, width=44, color=False).plan({"properties": props}, "12" * 32, "cedar")
        shown = out.getvalue()
        self.assertLess(shown.index("CONTRADICTED"), shown.index("SUPPORTED"))
        self.assertIn("not a formal proof", " ".join(shown.split()))
        self.assertIn("spec.md:1", shown)
        self.assertNotIn("\033", shown)
        self.assertLessEqual(max(map(len, shown.splitlines())), 44)

    def test_terminal_controls_are_never_forwarded(self):
        self.assertNotIn("\033", safe("\033]52;c;AAAA\a"))
        self.assertNotIn("\u202e", safe("quoted\u202e"))
        self.assertNotIn("\n", safe("untrusted\nheader"))

    def test_pixel_logo_shape_and_terminal_fallback(self):
        mark = tuple(pixel_mark())
        self.assertEqual(len(mark), 14)
        self.assertTrue(all(line.count("▀") + line.count("▄") <= 28 for line in mark))
        self.assertTrue(any("38;5;208" in line for line in mark))
        self.assertTrue(any("48;5;227" in line or "38;5;227" in line for line in mark))
        out = io.StringIO()
        View(out, width=80, color=False).launch()
        self.assertIn("████", out.getvalue())
        self.assertIn("Code Audits / LEAN 4", out.getvalue())
        self.assertGreater(len(next(wordmark(BRAND_NAME))), 44)
        self.assertNotIn("\033", out.getvalue())

    def test_stacked_wordmark_is_heavy_and_fits_normal_and_narrow_terminals(self):
        lean = tuple(wordmark("LEAN"))
        cat = tuple(wordmark("CAT"))
        self.assertEqual(len(lean), 7)
        self.assertEqual(len(cat), 7)
        out = io.StringIO()
        View(out, width=60, color=False).launch()
        lines = out.getvalue().splitlines()
        self.assertEqual(lines[1:8], ["  " + row for row in lean])
        self.assertEqual(lines[9:16], ["  " + row for row in cat])
        self.assertEqual(lines[17].strip(), "Code Audits / LEAN 4")
        self.assertTrue(all(len(line) <= 60 for line in lines))
        small = io.StringIO()
        View(small, width=24, color=False).launch()
        self.assertIn("  LEAN\n  CAT", small.getvalue())

    def test_own_tones_emit_color_when_enabled(self):
        out = io.StringIO()
        View(out, color=True).header("REVIEW", "synthetic")
        self.assertIn("\033[38;5;117m", out.getvalue())


if __name__ == "__main__":
    unittest.main()
