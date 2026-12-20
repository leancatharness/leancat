"""The LEAN CAT terminal view; JSON artifacts and verification live elsewhere."""
import os
import shutil
import sys
import textwrap
import unicodedata
from collections import Counter

from leancat.logo_pixels import ART, PALETTE

INK = {
    "blue": "38;5;117", "gray": "38;5;246", "white": "1;38;5;255",
    "amber": "1;38;5;221", "red": "1;38;5;210", "green": "1;38;5;151",
}
BADGES = {
    "contradicted_in_input": ("CONTRADICTED", "red", 0),
    "vacuous": ("VACUOUS", "amber", 1),
    "unknown": ("UNRESOLVED", "gray", 2),
    "supported_in_input": ("SUPPORTED", "green", 3),
}
RESULTS = {
    "some_schedule_finishes": ("At least one schedule completes the job", "amber"),
    "bounded_completion_not_guaranteed": ("Not every schedule meets the deadline", "red"),
    "every_schedule_finishes_by_deadline": ("Every modeled schedule meets the deadline", "green"),
    "only_released_jobs_can_finish": ("Only released jobs can complete", "green"),
    "authorization_holds_vacuously": ("Authorization holds vacuously", "amber"),
    "eligible_withdrawal_is_not_available": ("An eligible request cannot succeed", "red"),
    "only_owner_can_withdraw": ("Only the owner can withdraw", "green"),
    "eligible_withdrawal_succeeds_with_correct_balance": (
        "Eligible withdrawals succeed with the correct balance", "green"
    ),
}



BRAND_NAME = "LEAN CAT"
XTERM_LOGO = (16, 235, 242, 208, 130, 227, 220, 131)

# Heavy seven-row wordmark. Terminal background runs leave no gaps inside strokes.
LETTER = {
    "E": ("1111111", "1111111", "1100000", "1111110", "1100000", "1111111", "1111111"),
    "U": ("1100011", "1100011", "1100011", "1100011", "1100011", "1111111", "0111110"),
    "C": ("0111111", "1111111", "1100000", "1100000", "1100000", "1111111", "0111111"),
    "L": ("1100000", "1100000", "1100000", "1100000", "1100000", "1111111", "1111111"),
    "I": ("111111", "111111", "001100", "001100", "001100", "111111", "111111"),
    "D": ("1111110", "1111111", "1100011", "1100011", "1100011", "1111111", "1111110"),
    "A": ("0111110", "1111111", "1100011", "1111111", "1111111", "1100011", "1100011"),
    "G": ("0111111", "1111111", "1100000", "1101111", "1100011", "1111111", "0111111"),
    "N": ("1100011", "1110011", "1111011", "1101111", "1100111", "1100011", "1100011"),
    "T": ("1111111", "1111111", "0011100", "0011100", "0011100", "0011100", "0011100"),
}


def wordmark(word, color=False, scale=1):
    for row in range(7):
        mask = "    ".join("  ".join(LETTER[c][row] for c in part) for part in word.split())
        mask = "".join(c * scale for c in mask).rstrip("0 ")
        if not color:
            yield mask.translate(str.maketrans({"1": "█", "0": " "}))
        else:
            from itertools import groupby
            runs = []
            for lit, cells in groupby(mask, key=lambda ch: ch == "1"):
                span = " " * sum(1 for _ in cells)
                runs.append("\033[48;5;221m" + span + "\033[0m" if lit else span)
            yield "".join(runs)


def pixel_mark(rgb=False):
    def color(index, channel):
        if index == ".":
            return str(39 if channel == 38 else 49)
        n = int(index)
        if rgb:
            return f"{channel};2;" + ";".join(map(str, PALETTE[n]))
        return f"{channel};5;{XTERM_LOGO[n]}"

    for y in range(0, len(ART), 2):
        last = None
        chunks = []
        for above, below in zip(ART[y], ART[y + 1]):
            if below == "." and above == ".":
                key, glyph = (".", "."), " "
            elif above == ".":
                key, glyph = (below, "."), "▄"
            else:
                key, glyph = (above, below), "▀"
            if key != last:
                fg, bg = key
                chunks.append(f"\033[{color(fg, 38)};{color(bg, 48)}m")
                last = key
            chunks.append(glyph)
        yield "".join(chunks) + "\033[0m"


def safe(value):
    # Never forward terminal controls, including ANSI/OSC and Unicode bidi overrides,
    # from model text, evidence files, paths, or tool errors.
    return "".join(" " if unicodedata.category(c).startswith("C") else c for c in str(value))


class View:
    def __init__(self, out=None, width=None, color=None):
        self.out = out if out is not None else sys.stdout
        self.width = max(24, min(92, width or shutil.get_terminal_size((82, 24)).columns))
        self.color = (self.out.isatty() and "NO_COLOR" not in os.environ and
                      os.environ.get("TERM") != "dumb") if color is None else color

    def paint(self, value, tone):
        value = safe(value)
        return f"\033[{INK[tone]}m{value}\033[0m" if self.color else value

    def write(self, value=""):
        print(value, file=self.out)

    def para(self, value, tone="gray", indent=4):
        lines = textwrap.wrap(safe(value), width=self.width - indent, replace_whitespace=True)
        for line in lines:
            self.write(" " * indent + self.paint(line, tone))

    def header(self, mode, detail):
        rule = "─" * self.width
        self.write("")
        self.write(self.paint(rule, "blue"))
        self.write(self.paint("  L E A N   C A T", "white"))
        self.para(f"VERIFICATION CONSOLE / {mode}", "blue", indent=2)
        self.para(detail, indent=2)
        self.write(self.paint(rule, "blue"))

    def launch(self, subtitle="Solana Rust / Rootbit / Rattle · Lean 4"):
        self.write()
        words = BRAND_NAME.split()
        ink_width = max(len(row) for word in words for row in wordmark(word))
        if ink_width + 2 <= self.width:
            scale = 2 if ink_width * 2 + 2 <= self.width else 1
            for word in words:
                for row in wordmark(word, self.color, scale):
                    self.write("  " + row)
                self.write()
        else:
            for word in words:
                self.para(word, "white", 2)
            self.write()

        self.para("Code Audits / LEAN 4", "blue", 2)
        self.write()
        if self.color and self.width >= 56:
            logo = tuple(pixel_mark(os.environ.get("COLORTERM") in {"truecolor", "24bit"}))
            labels = {
                4: ("L E A N   C A T", "white"),
                6: (subtitle, "blue"),
                8: ("Paste a GitHub URL or local path", "gray"),
                10: ("/open <repo>  ·  /case cedar  ·  /help", "gray"),
            }
            for index, row in enumerate(logo):
                label, tone = labels.get(index, ("", "gray"))
                self.write("  " + row + ("    " + self.paint(label, tone) if label else ""))
        else:
            self.para("Paste a GitHub URL or local path, or type /help.", "gray", 2)

    def provider_picker(self, providers):
        self.write()
        self.para("CHOOSE YOUR PROVIDER", "amber", 2)
        for num, _key, label, hint in providers:
            num_txt = self.paint(f"{num}", "amber" if num != "0" else "gray")
            lbl_txt = self.paint(f"{label:<21}", "white" if num != "0" else "gray")
            hint_txt = self.paint(hint, "gray")
            self.write(f"    {num_txt}  {lbl_txt}  {hint_txt}")

    def stage(self, name, loaded, approved, proved):
        statuses = (
            ("REVIEW", "draft ready" if loaded else "no draft", "blue"),
            ("APPROVAL", "recorded" if approved else "pending", "green" if approved else "amber"),
            ("LEAN", "checked" if proved else ("ready" if approved else "locked"),
             "green" if proved else "gray"),
        )
        self.write()
        self.para(f"CASE / {name.upper()}", "white", 2)
        if self.width >= 68:
            self.write("  " + self.paint("  ›  ", "gray").join(
                self.paint(f"{label} {status}", tone) for label, status, tone in statuses
            ))
        else:
            for label, status, tone in statuses:
                self.para(f"{label} {status}", tone, 2)

    def findings(self, plan, sha):
        totals = Counter(p["status"] for p in plan["properties"])
        self.write()
        self.para("PROPOSED PROPERTIES   /   " + sha[:12], "blue", 2)
        self.para(" · ".join(f"{n} {BADGES[k][0].lower()}" for k, n in sorted(
            totals.items(), key=lambda row: BADGES[row[0]][2])), "gray", 2)
        for i, prop in enumerate(self.ordered(plan), 1):
            label, tone, _ = BADGES[prop["status"]]
            self.para(f"{i:02d}  {label}", tone, 2)
            self.para(prop["property"], "white")

    def help(self):
        self.write()
        self.para("LEAN CAT / COMMANDS", "blue", 2)
        for text in (
            "/open <path|url>  Audit a local Solana Rust, Rootbit (.root), Rattle (.rt), or Lean 4 repo/file, or GitHub URL",
            "/clear            Reset to a blank session",
            "/connect          Choose or switch BYOK LLM provider (Anthropic, OpenAI, Google, Venice, ...)",
            "/config           Show masked BYOK configuration & cross-model routes",
            "/doctor           Check connected providers, Lean 4 / Aeneas toolchain, and git",
            "/mcp [claude|cursor|codex|antigravity|hermes]  Print MCP setup config",
            "/audit [--llm]    Re-run security audit (--llm or --agentic opts in)",
            "/findings         List audit findings or proposed properties",
            "/finding LC-001   Inspect a Solana security finding in detail",
            "/surface          Inspect Solana Attack-Surface Privilege Matrix & Readiness",
            "/graph [--json]   Inspect Cross-File Workspace Call Graph, PDA & state matrix",
            "/poc [LC-001 ...] Generate offline Solana exploit PoC templates (litesvm/anchor)",
            "/contracts        Inspect inline /// @leancat Rust contracts & Lean 4 signatures",
            "/exploits [query] Browse or search historic Solana exploit playbooks",
            "/aeneas           Aeneas Rust-to-Lean 4 readiness & --verify-impl proofs",
            "/bench [--suite]  Run Solana security benchmark suite (--suite/--json)",
            "/propose          Show the Lean 4 formal verification proposal",
            "/toggle FV-001    Include or exclude a Lean 4 candidate before approval",
            "/approve          Review and SHA-256 approve the current plan/proposal",
            "/prove [--repair] Run Lean 4 verification after approval (--only/--repair)",
            "/verdict [path]   Print or export the .verdict.axioms trust receipt after /prove",
            "/export out.html  Export Audit + FV dossier (.html, .md, .sarif, or .json)",
            "/evidence 1       Read reasoning and cited source (synthetic cases)",
            "/case slate       Switch synthetic case: cedar, marble, quartz, slate",
            "/review           Ask LLM for a fresh synthetic case draft",
            "/status           Show current audit, approval, and Lean state",
            "/json             Print full JSON artifact",
            "/quit             Close the console",
        ):
            self.para(text, "white", 2)

    def note(self, text, tone="blue"):
        self.para("• " + text, tone, 2)

    @staticmethod
    def ordered(plan):
        return sorted(plan["properties"], key=lambda p: BADGES[p["status"]][2])

    def plan(self, draft, plan_hash, name, approved=False):
        self.header("01 · REVIEW PLAN", f"{name.upper()}  /  Codex source review, not a formal proof")
        totals = Counter(p["status"] for p in draft["properties"])
        self.para("  /  ".join(f"{n} {BADGES[k][0].lower()}" for k, n in sorted(
            totals.items(), key=lambda row: BADGES[row[0]][2])), "white", 2)
        self.para(f"Plan {plan_hash[:12]}   ·   {'APPROVED' if approved else 'AWAITING APPROVAL'}",
                  "green" if approved else "amber", 2)
        for i, prop in enumerate(self.ordered(draft), 1):
            label, tone, _ = BADGES[prop["status"]]
            self.write()
            self.para(f"{i:02d}  {label}", tone, 2)
            self.para(prop["property"], "white")
            self.para(prop["why"])
            cited = " · ".join(f'{e["file"]}:{e["line"]}' for e in prop["evidence"])
            self.para(cited, "blue")
            if prop["assumptions"]:
                self.para("Assumes: " + " ".join(prop["assumptions"]))

    def evidence(self, draft, inputs, number):
        ordered = self.ordered(draft)
        if not 1 <= number <= len(ordered):
            raise ValueError("property number is out of range")
        prop = ordered[number - 1]
        label, tone, _ = BADGES[prop["status"]]
        self.header(f"EVIDENCE {number:02d}", prop["property"])
        self.para(label, tone, 2)
        self.para(prop["why"], "white", 2)
        if prop["assumptions"]:
            self.para("Assumes: " + " ".join(prop["assumptions"]), "gray", 2)
        self.write()
        for ref in prop["evidence"]:
            name, line = ref["file"], ref["line"]
            self.para(f"{name}:{line}", "blue", 2)
            self.para(inputs[name].splitlines()[line - 1], "white")

    def result(self, report):
        self.header("02 · LEAN RESULT", "Fixed model checked / Not linked to an implementation.")
        for item in report["results"]:
            label, tone = RESULTS[item["conclusion"]]
            self.write()
            self.para(label, tone, 2)
            self.para(item["theorem"])
            self.para("Axioms: " + (", ".join(item["axioms"]) or "none"))
        self.write()
        self.para(f'Tied to plan {report["plan_sha256"][:12]}. This does not check every '
                  "suggested property or prove source-to-model equivalence.", "gray", 2)
