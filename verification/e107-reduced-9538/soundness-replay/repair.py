from pathlib import Path
import hashlib, json, sys
old=Path(sys.argv[1]);dest=Path(sys.argv[2])
d=lambda data:hashlib.sha256(data).hexdigest()
src=old.read_bytes()
assert d(src)=='53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703'
proof=src.decode()
s='    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.mul_comm]'
assert proof.count(s)==2
first='    have hdiv : (i * 2 + 1) / 2 = i := by omega\n    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm, hdiv]';second='    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm]'
proof=proof.replace(s,first,1).replace(s,second,1)
mark='private instance (b : Signs) : Decidable (Allowed b) := by'
assert proof.count(mark)==1
proof=proof.replace(mark,'set_option synthInstance.maxSize 2048 in\n'+mark)
assert proof.replace(first,s,1).replace(second,s,1).replace('set_option synthInstance.maxSize 2048 in\n'+mark,mark)==src.decode()
data=proof.encode();dest.mkdir(exist_ok=True,parents=True);(dest/'proofs').mkdir(exist_ok=True)
(dest/'proofs'/old.name).write_bytes(data)
mf=json.loads((old.parent.parent/'manifest.json').read_bytes())
mf.update(source_sha256=d(data),bytes=len(data),base_source_sha256=d(src),git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),stock_native='full registered target pending')
(dest/'manifest.json').write_text(json.dumps(mf,indent=2)+'\n')
print(len(data),d(data),mf['git_blob'])
