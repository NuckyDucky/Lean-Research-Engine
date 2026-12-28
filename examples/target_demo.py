"""Try the review planner on two synthetic exports in a disposable catalogue."""
from contextlib import closing
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from engine import Engine
from engine.protocol import dispatch
from engine.target_queue import run


def example(label, branch, fingerprint):
    def theorem(name, result, *uses):
        return dict(module=label,line=1,name=name,kind="theorem",status="loaded",statement=result,
                    tree=["const",result,[]],dependencies=list(uses),type_dependencies=[],axioms=[])
    return dict(toolchain="demo-fixture",fingerprint=fingerprint*64,imports=[label],rows=[
        theorem(branch+".goal","Goal",branch+".step"),
        theorem(branch+".step","Step","Shared.bound",branch+".input"),
        theorem("Shared.bound","Bound"),
        theorem(branch+".input",branch+"Input")])


def main():
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"research.db"
        with closing(Engine(path)) as engine:
            engine.environment(example("ProjectOne","A","a"),"one")
            engine.environment(example("ProjectTwo","B","b"),"two")
        args = dict(ident="A.goal",label="one",focus=["Shared.bound"],verify_focus=True)
        with closing(Engine(path,readonly=True)) as reader:
            plan = dispatch(reader,"history",dict(args,targets=True))
        print("Synthetic example. No Lean check was run.")
        print(json.dumps(plan,indent=2))
        for actor in ("reviewer-1","reviewer-2"):
            result = run(path,"targets",dict(args,claim=actor))
            task = result["tasks"][0]
            assignment = result["assignment"]
            print(actor,task["kind"],task["names"])
            run(path,"target-note",dict(task=task["id"],actor=actor,lease=assignment["lease"],
                action="done",reason="Synthetic review of "+", ".join(task["names"])))
        print("Events recorded in the disposable catalogue",len(run(path,"target-log",{})["events"]))


if __name__ == "__main__":
    main()
