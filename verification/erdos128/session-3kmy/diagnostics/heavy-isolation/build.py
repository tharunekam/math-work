from pathlib import Path
import ast
import difflib
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "probe-heavy-split-controls"
source = (BASE / "probe_heavy_mesh.py").read_text()


def replace(old, new):
    global source
    assert source.count(old) == 1, old[:100]
    source = source.replace(old, new)


specs = json.loads((HERE / "derived-source-bindings.json").read_bytes())
replace("GEOMETRY_THEOREMS = [", "ISOLATION_TIMEOUT_SECONDS = 300\nISOLATION_DERIVATIONS = " + json.dumps(specs, indent=4) + "\nGEOMETRY_THEOREMS = [")
replace("\ndef main():", (HERE / "derive-function.txt").read_text() + "\ndef main():")
replace('''        "probe_source": binding(Path(__file__)),''', '''        "isolation": {
            "status": "not_started", "sources": [], "stages": [], "objects": [],
            "private_object_receipts": [], "per_command_timeout_seconds": ISOLATION_TIMEOUT_SECONDS,
            "scope": "Two standalone diagnostic prefixes derived from exact HeavyMesh bytes. Their modules "
                     "are never imported by original sources or the original named-axiom audit and never "
                     "substitute for the original RouterFinal/HeavyMesh compile/kernel/axiom gate.",
        },
        "probe_source": binding(Path(__file__)),''')
replace('''        for module in COMPILE_TARGETS:
''', (HERE / "isolation-body.txt").read_text() + '''        for module in COMPILE_TARGETS:
            if module == "HeavyMesh":
                run_isolation()
''')
replace('''        checked_modules = deps + COMPILE_TARGETS
''', '''        check(result["isolation"]["status"] == "passed", "Isolation diagnostics did not pass")
        checked_modules = deps + COMPILE_TARGETS
        check({spec["module"] for spec in ISOLATION_DERIVATIONS}.isdisjoint(checked_modules),
              "Original axiom audit would import a diagnostic-only module")
''')
replace('''        import resource
        previous_as = result["resident_memory_budget"]["unchanged_RLIMIT_AS"]''', '''        for entry in result["isolation"]["sources"]:
            require_binding(build / entry["filename"], entry)
        for entry in result["isolation"]["objects"]:
            require_binding(build / (entry["module"] + ".olean"), entry)
        import resource
        previous_as = result["resident_memory_budget"]["unchanged_RLIMIT_AS"]''')
replace('''    except Exception as error:
        result.update(status="failed_targeted_probe"''', '''    except Exception as error:
        if result["isolation"]["status"] == "running":
            result["isolation"].update(status="failed", ended_at_utc=utc())
        result.update(status="failed_targeted_probe"''')
ast.parse(source)
(HERE / "probe_heavy_mesh.py").write_text(source)
old_workflow = (BASE / "erdos128-heavy-mesh-probe-session-3kmy.yml").read_text()
workflow = old_workflow.replace("E128 bounded HeavyMesh RSS diagnostic (3kmy)",
                                "E128 bounded HeavyMesh RSS isolation (3kmy)")
workflow = workflow.replace("Monitor process-group RSS and check RouterFinal and HeavyMesh",
                            "Isolate imports and topSpan before the original bounded HeavyMesh gate")
assert workflow.count("timeout-minutes: 180") == 1
workflow = workflow.replace("timeout-minutes: 180", "timeout-minutes: 240")
(HERE / "erdos128-heavy-mesh-probe-session-3kmy.yml").write_text(workflow)
diff = "".join(difflib.unified_diff((BASE / "probe_heavy_mesh.py").read_text().splitlines(True),
                                  source.splitlines(True), fromfile="reviewed-source411-helper.py",
                                  tofile="isolation-helper.py"))
diff += "".join(difflib.unified_diff(old_workflow.splitlines(True), workflow.splitlines(True),
                                   fromfile="reviewed-workflow.yml", tofile="isolation-workflow.yml"))
(HERE / "narrow.diff").write_text(diff)
print("Generated isolation helper", len(source.encode()), "bytes; workflow", len(workflow.encode()), "bytes")
