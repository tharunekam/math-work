from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
modules=["AnchorFrame","AnchorShape","NineSeeds","NineSeparationCore","NineSeparationPage00","NineSeparationPage01","NineSeparationPage02","NineSeparationPage03","NineSeparationPage04","NineSeparationPage05","NineSeparationPage06","NineSeparationPage07","NineSeparationPage08","NineSeparationPage09","NineSeparationAll","AnchorNumerals"]
hashes={"AnchorFrame":"aaa621e43f1b3428d1cca4fcde665420a8c73529262da390b51c46b0578d99f9","AnchorShape":"329291f40169fdb3f9597a82e2607522069f79c8b5772805f532967cf87a647b","NineSeeds":"714fb733015bbe4afa8db895e512b183b835c299f63b5e0f00c69c77ae9af33f","NineSeparationCore":"57acf79f87571c7200ec3d09e7bb115d2317fe835d7e4ba4ed057871470ec43c","NineSeparationPage00":"bef337cce9e27592bfff7f4979ca1bfbfc23183e34702728025db805b6fa866c","NineSeparationPage01":"8dc88b460d46f436d3df419c85af296b738e25bff3ab44e95e278b662750241a","NineSeparationPage02":"f37e7fec3b3de35dd38c2cb5ef66d7ce39a146fd9ce93fb0be4a0807a9bad44e","NineSeparationPage03":"3c1924cff434bcc30bfa5b8030ad037a4d7d16c3ec1a07be7384bf8bc8d6feca","NineSeparationPage04":"d4c302686ea0b243b631231cec831b0eef7211a41c016386c5a099941e94c296","NineSeparationPage05":"d7da4367d8d0c12dfeac8967b50b22b276ba62d969e83fc6cba23fad142b8e21","NineSeparationPage06":"cacd997651a0d595e9d46c2bf64b5b63ac06b9decc69e2e3bf65569ac9b24e73","NineSeparationPage07":"d2ebee57d88fc9e82c66997b79b810879c734fa244ad574c4d840c7b2e292484","NineSeparationPage08":"3b0b6b43a5ae677fc10d532c62513c8c8ac7a9f5d67697ea151d2e3f27597d67","NineSeparationPage09":"c7bf0e676c4196e613e1d5c7bb7c8ffe7eeb8115bef185adaffc002278d2fa32","NineSeparationAll":"f7bba141aec2dd567486a9a2285a4a68aea0d887b7e4a1f0a08ef109594edc39","AnchorNumerals":"be8c5a50116ffbfb6f43a82a3ce970c76a529bd4147b361da68eef4f48b7a640"}
with tempfile.TemporaryDirectory() as scratch:
    work=Path(scratch)
    env=dict(os.environ,LEAN_PATH=str(work))
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    checks={"lean":version,"coverage":"universal normalized outside-site discrimination on all 57 nine-site five-hue charts","steps":[]}
    for mod in modules:
        src=base/(mod+".lean")
        assert hashlib.sha256(src.read_bytes()).hexdigest()==hashes[mod]
        shutil.copy2(src,work/src.name)
        cmd=["lean","-j1","-o",mod+".olean",src.name]
        proc=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors="replace")
        print(mod,proc.stdout,flush=True)
        step={"module":mod,"sha256":hashes[mod],"command":cmd,"exit_code":proc.returncode,"output":proc.stdout}
        checks["steps"].append(step)
        (out/"kernel.json").write_text(json.dumps(checks,indent=2)+"\n",encoding="utf-8")
        proc.check_returncode()
        for theorem in re.findall(r"^#print axioms ([\w.]+)",src.read_text(encoding="utf-8"),re.M):
            lines=[line for line in proc.stdout.splitlines() if "'"+theorem+"'" in line]
            assert len(lines)==1 and "sorryAx" not in lines[0],(theorem,lines)
            if "depends on axioms:" in lines[0]:
                assert set(re.findall(r"[\w.]+",lines[0].split("[",1)[1].split("]",1)[0]))<={"Classical.choice","propext","Quot.sound"}
            else:assert "does not depend on any axioms" in lines[0]
