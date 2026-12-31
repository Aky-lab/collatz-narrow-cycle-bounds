"""Recompute the finite bridge, optionally including the full certificate."""
from pathlib import Path
import subprocess
import sys
import os

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Assertions must be enabled")
base = Path(__file__).resolve().parent
subprocess.run(["lean", "Proof.lean"], cwd=base, check=True)
subprocess.run([sys.executable, "checks/bridge.py"], cwd=base, check=True)
if "--full" in sys.argv:
    subprocess.run([sys.executable, "checks/finite_log_ratio.py"], cwd=base, check=True)
else:
    print("Large certificate skipped. Use --full to include it.")
