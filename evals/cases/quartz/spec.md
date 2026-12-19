# Local document-processing queue

Only released jobs may be completed.
A pending job that stays released must be complete by the end of the second tick.
Tick delivery is assumed; no fairness or worker-choice assumption is permitted.
