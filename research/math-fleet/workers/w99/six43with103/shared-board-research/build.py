from pathlib import Path
import hashlib,json
b=Path(__file__).resolve().parent;src=next((b.parent/'candidate').glob('*.lean'));s=src.read_text();i=s.index('namespace BudgetWalk.Literal\nopen Ambient Market\ndef cache')
head=s[:i]+(b/'SharedBoards.lean').read_text()+'\n';tail=s[i:];i=tail.index('def proposeParts ');end=tail.index('def ck0 ',i)
tail=tail[:i]+'''def proposeParts (k : Key) (cs : List Key) (guide : Nat) :=
  Market.Rebate.Shared.certificate pool (cache cs) 240 k.N k.t k.O guide

theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Shared.Parts) (c : Closed cs)
    (h : Market.Rebate.Shared.Checked pool (cache cs) p)
    (repr : p.key = k := by rfl) : Dead k.N k.t k.O := by
  rw [← repr]
  exact Market.Rebate.Shared.close valid (cacheClosed cs c) p h

theorem verifyParts (cs : List Key) (p : Market.Rebate.Shared.Parts)
    (h : Market.Rebate.Shared.Checked pool (cache cs) p := by constructor <;> decide +kernel) :
    Market.Rebate.Shared.Checked pool (cache cs) p := h

'''+tail[end:].replace('Market.Rebate.Parts','Market.Rebate.Shared.Parts').replace('Market.Rebate.Checked','Market.Rebate.Shared.Checked')
out=b/'candidate'/src.name;out.parent.mkdir(exist_ok=True);out.write_text(head+tail)
print(out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest())
