"""Run from the repository root with lake env python .../verify.py [--replay]."""
from pathlib import Path
import argparse
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
MODULES = ["Bits", "Arithmetic", "Assign", "Seed", "Word", "Segments", "Test", "Bounds"]
FLAGS = ["-j1", "-s131072", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DmaxHeartbeats=4000000", "-DmaxSynthPendingDepth=3"]


def verify(replay):
    with tempfile.TemporaryDirectory(prefix="prime-interval-") as d:
        out = Path(d)
        (out / "PrimeInterval").mkdir()
        env = dict(os.environ, LEAN_NAT_MAX_SIZE="2000000000")
        # Lake may provide relative paths. Resolve them before changing directory.
        libraries = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(out), *libraries])

        def lean(*args):
            print("lean", *args, flush=True)
            subprocess.run(["lean", *args], env=env, cwd=ROOT / "lean", check=True)

        lean("--version")
        for name in [f"PrimeInterval/{s}" for s in MODULES] + ["PrimeInterval"]:
            lean(*FLAGS, "-o", str(out / (name + ".olean")), name + ".lean")
        lean("-j1", "-s131072", str(ROOT / "checks" / "Check.lean"))
        if replay:
            lean("-j1", "-s131072", "--run", str(ROOT / "checks" / "Replay.lean"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay all nine modules")
    verify(parser.parse_args().replay)
