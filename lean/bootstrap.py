"""Fetch the unified project's locked dependencies and imported Mathlib modules."""
import json
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parent)
lock = json.loads(Path("lake-manifest.json").read_text())
packages = Path(lock["packagesDir"])


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


# Fetch only the locked commit, even for the large Formal Papers repository.
for dep in lock["packages"]:
    repo = packages / dep["name"].strip("«»")
    if not repo.exists():
        repo.mkdir(parents=True)
        git(repo, "init", "-q")
        git(repo, "remote", "add", "origin", dep["url"])
    if not (repo / ".git").is_dir() or git(repo, "remote", "get-url", "origin") != dep["url"]:
        raise SystemExit(f"Unexpected checkout: {repo}")
    if not (repo / ".git" / "index").exists():
        git(repo, "fetch", "--depth=1", "origin", dep["rev"])
        git(repo, "checkout", "--detach", dep["rev"])
    if git(repo, "rev-parse", "HEAD") != dep["rev"]:
        raise SystemExit(f"Expected {dep['rev']} in {repo}")
    print(repo.name, dep["rev"], flush=True)

# Walk HGM as well as the two external Lean libraries.
seen = set()
roots = {"HGM": Path("."), "PaperLib": packages / "FormalPapers", "TauCeti": packages / "TauCeti"}


def visit(source):
    for name in re.findall(r"^(?:(?:public|meta) )*import\s+([\w.]+)", source.read_text(), re.M):
        if name in seen:
            continue
        seen.add(name)
        root = name.split(".")[0]
        if root in roots:
            visit(roots[root] / (name.replace(".", "/") + ".lean"))


visit(Path("HGM.lean"))
targets = sorted(name for name in seen if name.startswith("Mathlib."))
os.environ.setdefault("MATHLIB_CACHE_DIR", str(Path(".lake/mathlib-cache").resolve()))
subprocess.run(["lake", "exe", "mathlib/cache", "get", *targets], check=True)
