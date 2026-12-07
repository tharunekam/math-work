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
modules=["AnchoredDeck","TenAnchorATables","TenAnchorAPage00","TenAnchorAPage01","TenAnchorAPage02","TenAnchorAPage03","TenAnchorAPage04","TenAnchorAPage05","TenAnchorAPage06","TenAnchorAPage07","TenAnchorAPage08","TenAnchorAPage09","TenAnchorAPage10","TenAnchorAPage11","TenAnchorAPage12","TenAnchorAPage13","TenAnchorAPage14","TenAnchorAPage15","TenAnchorAPage16","TenAnchorAPage17","TenAnchorAAll","TenAnchorBTables","TenAnchorBPage00","TenAnchorBPage01","TenAnchorBPage02","TenAnchorBPage03","TenAnchorBPage04","TenAnchorBPage05","TenAnchorBPage06","TenAnchorBPage07","TenAnchorBPage08","TenAnchorBPage09","TenAnchorBPage10","TenAnchorBPage11","TenAnchorBPage12","TenAnchorBPage13","TenAnchorBPage14","TenAnchorBAll"]
hashes={"AnchoredDeck":"d8c9757f29855d18a0ff6d51c3f0a25a690df2076bc3567b8b1c03076879a28e","TenAnchorATables":"4bbdf7aecfeacc53dfdc5dda0e2ad1757050f86147a4598d41d4f7d3843d82ff","TenAnchorAPage00":"eb80458f2b28dd3d4a719cee22c6f1fdea7e67148c85003e34482ac0113a61e3","TenAnchorAPage01":"747082383773eb2888a77443fceb30078bb722d46eed64336ecf392a9b8e8da4","TenAnchorAPage02":"ad0d0e4b043fca6ad006244f6b97a861f77627bbd278a5f7c2e7e1fa06965746","TenAnchorAPage03":"6166db2df64ad3344d7699ae44097876fb9ae68e7b7ca725e6111accffabfebb","TenAnchorAPage04":"9036d2b1b6178154511cc30195408ce452f1fc84d21965c682fe6bcc7a6fe0b0","TenAnchorAPage05":"8be3445a105000c878503e80745555ce0eba006329098bfa4c9d2580be39350a","TenAnchorAPage06":"205b76064df8dab65b5451f7b8ed190128422443b24a0d75e7272f40e471ff20","TenAnchorAPage07":"f2638e9b8aa8fd74dfe952e223c148a5934a3b760c29bb1a14c3197ae2c7e447","TenAnchorAPage08":"d509c84198d196fd7fd251322478555600c89f53f88468ae470181bf3c4bd224","TenAnchorAPage09":"a8e4abd1b2b013e6384b7cb4b29a52564c4605f65469e38b8d9f664bff680850","TenAnchorAPage10":"7c36dcc44c7dce265a0e98e2ffc774a1ad81e23f85ec5bb517819b51e0e640ed","TenAnchorAPage11":"79db93207d7d0282f41379904e3f6398761217a2fca067ca79ad81ce88a42541","TenAnchorAPage12":"496a4e9ceefe8fb9420f26efea152ca37653285e03c641b4f0f3ab7e0facb2ae","TenAnchorAPage13":"691f07411a3483d505bc6295bf01663cb73b940ac6bd833f491c2ed270557c64","TenAnchorAPage14":"b8d0541ffa7b9d792059dedef2cc6b771ccbbb1e9e84ad45f94ed9f0e2325079","TenAnchorAPage15":"395b635f02d4e167f443751522e076c65f7a4a4795326a63b5bcb34fab5f929e","TenAnchorAPage16":"5bb377a01b19378a4ed605e8508438d657b870b75b0344be77608f93511b6057","TenAnchorAPage17":"b0ea41ab7de4ef078323e14bfe18ff99410661d3145f372e92e16ff35f22c58a","TenAnchorAAll":"02d90b5555e6bcec42b98c821afc299a1dd414ade5b021831ac3dc5fdb4800c2","TenAnchorBTables":"fb152c09ffafae052344b867394270ae10e7d6e677960f8ebcf4d073532dd655","TenAnchorBPage00":"f9c6dec0e7a724e8ea32a24c82300d263f6353a0de41cd9469f48f27213accab","TenAnchorBPage01":"316d5c0a7d2fb2e08a4f719aa26a3523902317b6ce5c52e79edbcdd4b5ad6c87","TenAnchorBPage02":"2ef1fa7ff661661b4ad2e5067de26a400dd02d39d63e68d120e8d382288cbda7","TenAnchorBPage03":"0ca47dc519a976f17daa87fb07f7015f3f6180f78a9670da74e353b372a1ed88","TenAnchorBPage04":"84b447765f1a5799ec0d5ca598469985aa8a8f691f4f3c9c520f637bcc4ac618","TenAnchorBPage05":"0c0aa5cf35601f8986ebe31506e2e9c640c9bd6740bd7945377e6fd5dc2e14d0","TenAnchorBPage06":"e983a0f0c8555d2c2b86c5546cd0e18d7a4e1b773eec5fa66bd8e8b0703f88fd","TenAnchorBPage07":"d2699d32714519133eab8b2c6b79b3083175cf3db6c1be4f12b595320cee5f9d","TenAnchorBPage08":"7b08dfe05ab67193aa5d2585aa3f2871fbfe14c9110ad2e9f910ce5198d730af","TenAnchorBPage09":"ca60f5c8f654a87a54e52b15828ceaa1a1a6573dda971bb0497e69561cdbd703","TenAnchorBPage10":"536a289982e2330247b0f2c74a4750ec2932a4e30a295007246922937cae74f2","TenAnchorBPage11":"10ded32163ff765ba99642c1f41b452d90b670ed1acf551593142a9a61f626ce","TenAnchorBPage12":"f882d8f97bc314f24b3a7d62fbc90be7d44c3edce34f6b58cc8275af0b192c03","TenAnchorBPage13":"2e2d1bcb981533003c5ecc68ba678c535763867b8dc3e1a237df5e63887a0e36","TenAnchorBPage14":"d0324798a9051051c87eae02855367e37f293fb97b33b178ae8b5b6f54baaf1b","TenAnchorBAll":"45be348288a168ab54040629b4e0fb04851941cf3ca09969bd457f609e18de3b"}
with tempfile.TemporaryDirectory() as scratch:
    work=Path(scratch)
    env=dict(os.environ,LEAN_PATH=str(work))
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    checks={"lean":version,"coverage":"two packed anchor shapes at ten sites","steps":[]}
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
