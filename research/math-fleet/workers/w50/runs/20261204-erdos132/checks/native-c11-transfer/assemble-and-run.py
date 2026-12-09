from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

folder = Path("/tmp/w50-c11-transfer")
parts = [
  {
    "index": 0,
    "file": "part-00.py",
    "length": 5000,
    "sha256": "73b86f39b4302b76a4ef4588691aa90156b084c144171ae22db37fc8cf1dba6b"
  },
  {
    "index": 1,
    "file": "part-01.py",
    "length": 5000,
    "sha256": "490caf8bfb072547dac28b0189e7eb62261285875506c3bbaf9e3829777e79ff"
  },
  {
    "index": 2,
    "file": "part-02.py",
    "length": 5000,
    "sha256": "02c13b3a46a8bf5d7583948e1a1c0d826486c8c7f23e0bafb8abf183abbea6d2"
  },
  {
    "index": 3,
    "file": "part-03.py",
    "length": 5000,
    "sha256": "581335807c0d6391a917808a9bf0e3acb75e1514dbcd24ce5eb3ac5d8592747a"
  },
  {
    "index": 4,
    "file": "part-04.py",
    "length": 5000,
    "sha256": "a6e5532b9f52fa9c364ac4f2f97f4b9a2762c9007b20fce1a90666c18c06c18b"
  },
  {
    "index": 5,
    "file": "part-05.py",
    "length": 5000,
    "sha256": "278b40533ce8d2297512d2c78b42aed17a4c2d22216225fcf5b3279d16c099c4"
  },
  {
    "index": 6,
    "file": "part-06.py",
    "length": 5000,
    "sha256": "135cda7110f66fdef75b28c07ea8e1655756e7727823c452667acff6a0667268"
  },
  {
    "index": 7,
    "file": "part-07.py",
    "length": 5000,
    "sha256": "ff324b4c418e8a5033771229c47eedc65d07edfa7cf324fb58f390c16df4567a"
  },
  {
    "index": 8,
    "file": "part-08.py",
    "length": 5000,
    "sha256": "3fb6093a639dec2d5f83be3cbcfeafcd7c00f96bd6cd93d40f7db6d925b4d701"
  },
  {
    "index": 9,
    "file": "part-09.py",
    "length": 5000,
    "sha256": "16781446ce8df88bf613cacc12f1bab7df7e1e4131f9167b8fe58b1185cac35e"
  },
  {
    "index": 10,
    "file": "part-10.py",
    "length": 5000,
    "sha256": "fa2ba3e57b842cf34561d699f424d2c6d3ca10a450cb7124dc84470eb6ca3b9f"
  },
  {
    "index": 11,
    "file": "part-11.py",
    "length": 1332,
    "sha256": "f190362bd78269108e67f7e690b905f5fb1ef8bb2220ad00a502457667f2f6f4"
  }
]
values = []
for part in parts:
    value = (folder / ("part-" + str(part["index"]).zfill(2) + ".b64")).read_text(encoding="ascii")
    assert len(value) == part["length"]
    assert hashlib.sha256(value.encode("ascii")).hexdigest() == part["sha256"]
    values.append(value)
capsule = "".join(values)
assert len(capsule) == 56332
assert hashlib.sha256(capsule.encode("ascii")).hexdigest() == "d5372650bea7f1ecedf25410bbcbb54b2b9cdeb0bd048de03a7723dcc6b0392b"
body = "\nimport base64\nimport datetime\nimport gzip\nimport hashlib\nimport json\nimport os\nfrom pathlib import Path\nimport shutil\nimport subprocess\nimport sys\nimport tempfile\nimport traceback\n\npayload = json.loads(gzip.decompress(base64.b64decode(CAPSULE)))\nentry = payload[\"entry\"]\nwork = Path(tempfile.mkdtemp(prefix=\"w50-native-\" + payload[\"kind\"] + \"-\"))\nreceipt = {\n    \"kind\": payload[\"kind\"],\n    \"started_at\": datetime.datetime.now(datetime.timezone.utc).isoformat(),\n    \"python_version\": sys.version,\n    \"source_commit\": entry[\"commit\"],\n    \"source_sha256\": entry[\"sha256\"],\n    \"source_bytes\": entry[\"bytes\"],\n    \"capsule_git_commit\": os.environ.get(\"W50_CAPSULE_GIT_COMMIT\"),\n    \"workdir\": str(work),\n    \"commands\": [],\n    \"complete\": False,\n    \"Lean_check_performed\": False,\n}\nreceipt_path = work / \"receipt.json\"\n\n\ndef save():\n    receipt_path.write_text(json.dumps(receipt, indent=2) + \"\\n\", encoding=\"utf-8\")\n    print(json.dumps({\"checkpoint\": str(receipt_path), \"commands\": len(receipt[\"commands\"]),\n                      \"complete\": receipt[\"complete\"]}), flush=True)\n\n\ndef execute(name, arguments):\n    stdout_path = work / (name + \".stdout.log\")\n    stderr_path = work / (name + \".stderr.log\")\n    started = datetime.datetime.now(datetime.timezone.utc).isoformat()\n    with stdout_path.open(\"wb\") as stdout, stderr_path.open(\"wb\") as stderr:\n        process = subprocess.run(arguments, cwd=work, stdout=stdout, stderr=stderr)\n    record = {\n        \"name\": name, \"command\": arguments, \"started_at\": started,\n        \"completed_at\": datetime.datetime.now(datetime.timezone.utc).isoformat(),\n        \"exit_status\": process.returncode,\n        \"stdout\": stdout_path.read_text(encoding=\"utf-8\", errors=\"replace\"),\n        \"stderr\": stderr_path.read_text(encoding=\"utf-8\", errors=\"replace\"),\n    }\n    receipt[\"commands\"].append(record)\n    save()\n    if process.returncode:\n        raise RuntimeError(\"Native command failed for \" + name)\n    return record\n\n\ntry:\n    source = entry[\"source\"].encode(\"utf-8\")\n    assert len(source) == entry[\"bytes\"], \"Source byte length mismatch\"\n    assert hashlib.sha256(source).hexdigest() == entry[\"sha256\"], \"Source digest mismatch\"\n    source_path = work / entry[\"name\"]\n    source_path.write_bytes(source)\n    candidates = [\n        os.environ.get(\"CODEX_PRIMARY_RUNTIME_NODE\"),\n        shutil.which(\"node\"),\n        \"/opt/nvm/versions/node/v22.16.0/bin/node\",\n    ]\n    node = next((path for path in candidates if path and Path(path).is_file()), None)\n    if node is None:\n        raise RuntimeError(\"Native Node executable unavailable\")\n    receipt[\"node_version\"] = subprocess.check_output([node, \"--version\"], text=True).strip()\n    print(json.dumps({\"workdir\": str(work), \"node\": node,\n                      \"node_version\": receipt[\"node_version\"],\n                      \"source_digest_verified\": True}), flush=True)\n    save()\n    if payload[\"kind\"] == \"six\":\n        output = work / \"six-core.json\"\n        execute(\"six-core\", [node, str(source_path), \"4,29,308\", str(output)])\n        result = json.loads(output.read_text(encoding=\"utf-8\"))\n        assert [row[\"id\"] for row in result[\"results\"]] == [4, 29, 308]\n        assert all(not row[\"words\"] and not row[\"open\"] for row in result[\"results\"])\n        receipt[\"verified_cases\"] = [4, 29, 308]\n        receipt[\"result_file\"] = str(output)\n    else:\n        expected = {row[\"H\"]: row[\"state\"] for row in payload[\"expected\"]}\n        masks = sorted(expected)\n        assert len(masks) == 109\n        completed = {}\n        javascript = (\n            \"const fs=require('node:fs');\"\n            \"const solver=require(process.argv[1]);\"\n            \"const result=solver.run(20000,JSON.parse(process.argv[3]),\"\n            \"row=>console.log(JSON.stringify(row)));\"\n            \"fs.writeFileSync(process.argv[2],JSON.stringify(result)+'\\\\n');\"\n        )\n        for offset in range(0, len(masks), 10):\n            selected = masks[offset:offset + 10]\n            name = \"c11-\" + str(offset)\n            output = work / (name + \".json\")\n            record = execute(name, [node, \"-e\", javascript, str(source_path),\n                                    str(output), json.dumps(selected)])\n            result = json.loads(output.read_text(encoding=\"utf-8\"))\n            assert result[\"selectedCases\"] == len(selected)\n            assert [row[\"H\"] for row in result[\"cases\"]] == selected\n            for row in result[\"cases\"]:\n                assert row[\"H\"] not in completed\n                assert row[\"state\"] == expected[row[\"H\"]], \"Native state mismatch\"\n                assert not row[\"state\"][\"frontier\"] and not row[\"state\"][\"words\"]\n                completed[row[\"H\"]] = row[\"state\"]\n            record[\"exact_state_matches\"] = selected\n            receipt[\"verified_masks\"] = sorted(completed)\n            save()\n        assert set(completed) == set(expected)\n        receipt[\"verified_cases\"] = len(completed)\n        receipt[\"verified_nodes\"] = sum(state[\"nodes\"] for state in completed.values())\n        assert receipt[\"verified_nodes\"] == 24724\n    receipt[\"complete\"] = True\n    receipt[\"completed_at\"] = datetime.datetime.now(datetime.timezone.utc).isoformat()\n    save()\nexcept BaseException as error:\n    receipt[\"error\"] = str(error)\n    receipt[\"traceback\"] = traceback.format_exc()\n    save()\n    raise\n"
source = 'CAPSULE = "' + capsule + '"\n' + body
assert len(source.encode("utf-8")) == 61672
assert hashlib.sha256(source.encode("utf-8")).hexdigest() == "7bca96b8fd1ee5c3de5c7c3562c5ee69f4cec16218ae9fee5806ea70e6f570be"
script = folder / "capsule.py"
script.write_text(source, encoding="utf-8")
compile(source, str(script), "exec")
environment = os.environ.copy()
environment["W50_CAPSULE_GIT_COMMIT"] = "b6183aba38663ad6308cb60e8e3960647a8d76ef"
native_stdout = (folder / "capsule.stdout.log").open("wb")
native_stderr = (folder / "capsule.stderr.log").open("wb")
native_process = subprocess.Popen([sys.executable, "-u", str(script)], env=environment,
                                  stdout=native_stdout, stderr=native_stderr)
(folder / "process.json").write_text(json.dumps({"pid": native_process.pid,
    "command": [sys.executable, "-u", str(script)], "source_sha256": hashlib.sha256(source.encode("utf-8")).hexdigest()}) + "\n")
print("Native C11 capsule started", native_process.pid)
