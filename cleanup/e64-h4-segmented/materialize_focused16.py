from pathlib import Path
from hashlib import sha256
import re,sys,json,zlib,base64
p=Path(sys.argv[1]); raw=p.read_bytes()
assert sha256(raw).hexdigest()=='28f023ff67e48ca9aa1d402ddc11c872bbd355b530e975cabc30997ad23084e8'
s=raw.decode();a=s.index('private def board16 (i : Nat)');b=s.index('private def Data.tasks',a);t=s[a:b]
bs=re.findall(r'⟨\d+, 0x[0-9a-f]+, 0x[0-9a-f]+⟩',t)
ts=re.findall(r'Task\.(?:block \d+ \d+ \[[^\]]*\] \[[^\]]*\]|combine \d+ \d+ \[[^\]]*\])',t)
assert len(bs)==210 and len(ts)==30 and ts.pop()=='Task.combine 0 0 []'
extra,replace=json.loads(zlib.decompress(base64.b64decode('eNqVWUmSHSkMvYvXf4EQ41l+eGOHFx09+P671hOCRGRWdfWqQAjpaUT56/1+U3n11zt9//6ayxfXVw4viuGJeOPsd+K+i5yP7Stmz0F8clGqLyr1TnrgKo5UBE5rz/Jw1B+476TJRSBV2ne5nYTyRBAjJ4I8hEwLNmyDvV73PWtxbPmBzeH3VG9C2nexI2oXLfbBI6v8QGPA8dKEAlfxSS35xnczpD7fLMiDO/VG8UimvhjSAJxH+F1K0X6ywiJZOOmHeXlz6kXxDq2HFDEzxRMwRz0o7mom43bynL7YNECOxjxop5sm3Uu7ObPd/OFAtbDtbBkUrSg49ud5PvZl37dLke1hf7/C1gaVojsw3gVL9/1yu+39OdErp0MGnUJF0XGLT8IqDAlt3tcznbcs2unV0dhvj5TcxXmar16l5S1W+ZXavutp39UboQlhz3otFKNPxhDzE+8moLdHuiP0g9DLoVNav8S4C6F6E8rmhRR63Zl3xhtBCsldHuJcbWLvK3xQlos3LnG9qxLjbHfK5o2+dCTfJYTadh4mVGp30j6gibtPyCjpuFMoBOebnWI2CUHk8JaaWbLQH5yYKZADU0+KZMu2vQonv4rrDbqn7faiHXsno50X+maWEZa7Ioc0SI1ONgqnJNS1bN/ffvz1++ef38SfAT6VsL3fmGzUDe8Kuizg7yR/JSWIICVqAGSBlsFYaFFjgTtFFhECMxby/lPFAuNNxwLMDQuBHaFAXtgYcV2cFCNUYDSKUMHgGWgXWAiIpV9g70gAv4HTSBwNXKyGKRbDFJth4jAxdcPEZJhUNDDxAQW0hN51Qdm8NtRPb5lLzLOJ7SzNs5QMEecBhLgNIMR9AikTSB3OIb0uqRmVmfG4KbPAT4CRIBl2JLmesoefUB+lxg3+hH1HZGon/okkqxYYAkiopAQkkktxLOAiSFZl5AFkuVdK3EN56ZtGTeTChBpUz6UxVg7NOZrCrEdyLx9xyui0obOPk9ows/rSu/w8nXn5cCkzWwBJuApNvbiXms71shDZGQLwuaDYMmDDJjU8eJBFaDXLxHMHuSfTBwmzYnGFfnl+IptaRUOHvmEbiQoPRN7nFjD3PnlLr7kSGvqXH5aThlpoA25MutDy8/ffP/745xf0oCVI3UFcGHWtBVVGYiBoxS5e6AgsjaXN3ZNWRhwi/o+aH6VuHaLYtViqXSvFrpU2/Ezsq4bQk1que9EzjLnYN7ecyaApI3E2JxKbE0krGuBKH9EkTTm4tVpYKeURVloFVWmIJvG4A4lM6+0xhne1aX2kganOAqtpGEBH2ZLMlhyCTFhOuN6bPl24HwrUJKo20iYrFA0XPhxGHxHmWkbFiDrL3XpEIgFHIl8xQ+IK5bJ21fXlt61igehBG3JX/M1pCCAtLMZMkqakOiRRDoeTML+EmrZi2xNtyLwCvmROyzc3dZ0TFRXlo4fLsMlEmo0zrya7Vd2WzldUB3JZ+Zok1klA8L1Rnig25DsNx4zJTgyL40tigWhBQIhpex+HrOtpVk8SOA1Y43EYWzKEjcwhLRrUNlOhZcPcjlYl8yfLWMH74OIZujL0G7LZlprND7GHgYPKxNGz4egzfzsZjq7dXBzeNVtwdCCTOZi5uhrZXDK0rUfeHghgEhoHmvrqOJRqwwKYlB0I9GERJcFXPgeW4bOU/qTYBaDvZi618v4QhX3wcG/6+KTAPQ513rOBibTghJ2DomwAg4UcaWIWAaRdohAKF4soC+gvuOVdKNUjn9Cc6TNLlv6rY86p6HLgADJx07ynUy3s1Y4F3DqoAZOOBMBEfGDCh0DI8aveHdpW61iYVhe/YjndZfr1pRA/6fTMkJTNulHKAFeGJJZ52qOUrK+1pE89t8BN2UvkBWXECVAyHNYNXvS9TirsxS3k/D/1HQG6ZJ9tiSN8Is8H4hW07FHZWmTId2QKIkNa7Ts0cDRST8gHX69ng0CHEwZt0/OxPziyimj8YBzUxT3iq7RZWNSXLNVD9dZI6meN5DW9bV2TdIIgOEebpVg85h38sMZj7uBYjvdHnNqDfN5+DHsNANdwsbCNmeKD7rOw4UFqw1yWOcsBkOeAe6b8ud/G/WXSNQrNAl3pYs3O1bPes88G1k85Hh/5wyZ9WsXxzMfjLAmRQkrpM2xL9ErcKXr3gHCxPRikjy2aug6DopfqobeS6C29fMknK7rTtiX66gvL2lVU1g6ADb8SB+vg9ZjhpNQShfD4TEyblgDLrx3BCPiGwJSc3qFs4RGNvmkwEKD+vuALu78DOPTeRxnFIZ+QABv1dym8EblqaejvPZhw9N8EEWgE3fd/AXwtHnU=')))
base=int(bs[209].split(', ')[1],16)
for n,m,edges in extra:
 e=base
 for x in edges:
  u,v=divmod(x,22);e|=(1<<x)|(1<<(22*v+u))
 bs.append(f'⟨{n}, {hex(e)}, {hex(m)}⟩')
def pairs(xs):return '['+', '.join(f'({a}, {b})' for a,b in xs)+']'
def lit(t):
 if t[0]=='block':return f'Task.block {t[1]} {t[2]} {pairs(t[3])} {pairs(t[4])}'
 return f'Task.combine {t[1]} {t[2]} '+str(t[3])
ts[18:20]=list(map(lit,replace));N=len(ts);assert N==64 and len(bs)==333
def choose(xs,lo=0):
 if len(xs)==1:return xs[0]
 k=len(xs)//2
 return f'(if i < {lo+k} then {choose(xs[:k],lo)} else {choose(xs[k:],lo+k)})'
s=s[:a]+f'private def board16 (i : Nat) : PackedBoard :=\n  {choose(bs)}\n\nprivate def task16 (i : Nat) : Task :=\n  {choose(ts)}\n\ndef p16 : Data := ⟨{N}, 209, fun _ i => board16 i, task16⟩\n\n'+s[b:]
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
a=s.index(opts+'private theorem local16Chunk0');b=s.index(opts+'theorem schedule16',a)
prog='localCheck (programHinted 16 8 hint16 P16.packet.destination (P16.packet.read 16)) (p16.board 16)'
chunks=[(i,min(8,N-i)) for i in range(0,N,8)]
parts=[]
for k,(lo,n) in enumerate(chunks):
 parts.append(opts+f'private theorem local16Chunk{k} (j : Fin {n}) :\n    {prog} (p16.task ({lo} + j.val)) = true := by\n  fin_cases j <;> decide +kernel\n\n')
def dispatch(lo,hi,ind='  '):
 if hi-lo==1:
  start,n=chunks[lo]
  return ''.join(ind+x+'\n' for x in [f'have hj : i.val - {start} < {n} := by omega',f'have heq : {start} + (i.val - {start}) = i.val := by omega',f'have h := local16Chunk{lo} ⟨i.val - {start}, hj⟩',f'change {prog} (p16.task ({start} + (i.val - {start}))) = true at h','rw [heq] at h','exact h'])
 mid=(lo+hi)//2;cut=chunks[mid][0]
 return ind+f'by_cases hcut{cut} : i.val < {cut}\n'+ind+'·\n'+dispatch(lo,mid,ind+'  ')+ind+'·\n'+dispatch(mid,hi,ind+'  ')
parts.append(opts+f'theorem local16 (i : Fin {N}) :\n    {prog} (p16.task i.val) = true := by\n  have ib := i.isLt\n'+dispatch(0,len(chunks))+'\n')
s=s[:a]+''.join(parts)+s[b:];raw=s.encode();assert len(raw)==316124 and sha256(raw).hexdigest()=='7880571ea11b84df3119a644d25916e2caec45b0bd6edaa64962f0e45e41ad30'
p.write_bytes(raw);print(p,len(raw),sha256(raw).hexdigest())
