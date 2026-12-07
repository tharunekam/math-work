"""Replay W388's two closed upper bounds in a fresh checkout at the original donor pins."""
import argparse
import os
from pathlib import Path
import subprocess


SOURCE = "b86679efdfe1fa4825b51773b4983fc9edf56206"
SUBDIR = "research/math-fleet/workers/w388/verification/wheel-gap-census/logarithmic-upper"
REPOS = {
    "worker": ("tharunekam/math-work", SOURCE, [SUBDIR+"/explicit-saving",SUBDIR+"/sharp-signed"]),
    "numeric": ("tharunekam/math-work","40b33a2dc8a809d571fa3f64ae9f91dba59b43ec",[SUBDIR+"/reference-rational"]),
    "brunel": ("francoisbrunel/open-math-agents","12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2",["research/erdos687"]),
    "openai": ("openai/math","fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb",["lean"]),
    "formal": ("google-deepmind/formal-conjectures","9097e2f90e66d2f6244209cb1c07f7120d17ec53",
               ["FormalConjectures/ErdosProblems","FormalConjectures/GreensOpenProblems"]),
}


def checkout(parent,name,repo,commit,paths):
    target=parent/name
    subprocess.run(["git","init","--quiet",str(target)],check=True)
    def git(*args):
        subprocess.run(["git","-C",str(target),*args],check=True)
    git("remote","add","origin","https://github.com/"+repo+".git")
    git("sparse-checkout","init","--cone")
    git("sparse-checkout","set",*paths)
    git("fetch","--depth=1","--filter=blob:none","--no-tags","origin",commit)
    git("checkout","--detach","FETCH_HEAD")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path,help="fresh build directory")
    parser.add_argument("--lean-bin",type=Path,required=True,help="bin directory of Lean 4.34.1")
    args=parser.parse_args()
    directory=args.directory.resolve()
    directory.mkdir(parents=True,exist_ok=True)
    if any(directory.iterdir()):
        parser.error("the build directory must be empty")
    env=dict(os.environ,PATH=str(args.lean_bin.resolve())+os.pathsep+os.environ["PATH"],GITHUB_SHA=SOURCE)
    version=subprocess.check_output(["lean","--version"],env=env,text=True)
    if "5045d0056413266e57c625dcd7c365b10e377c52" not in version:
        parser.error("the archived replay requires the Lean 4.34.1 release compiler")
    for name,(repo,commit,paths) in REPOS.items():
        checkout(directory,name,repo,commit,paths)
    (directory/"result").mkdir()
    subprocess.run(["lake","exe","cache","get"],cwd=directory/"openai"/"lean",env=env,check=True)
    verifier=directory/"worker"/SUBDIR/"explicit-saving"/"verify.py"
    subprocess.run(["python3",str(verifier)],cwd=directory,env=env,check=True)
    print(directory/"result"/"strict-verdict.json")


if __name__=="__main__":
    main()
