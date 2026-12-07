"""Generate exact shared Lean state arrays and palette witnesses from raw W595 data."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from

HERE = Path(__file__).resolve().parent

def pack(digits, radix):
    value = 0
    for el in reversed(digits):
        if not 0 <= el < radix:
            raise ValueError(f"{el} is outside radix {radix}")
        value = value * radix + el
    return value

def unpack(word, radix, width):
    result = []
    for _ in range(width):
        word, digit = divmod(word, radix)
        result.append(digit)
    return result, word

def arr(values):
    return "#[" + ", ".join(hex(x) for x in values) + "]"

def digest(data):
    return sha256(data).hexdigest()

def save(path, lines):
    path.write_text("\n".join(lines) + "\n")

def make(data, output, chunk_size, proof_chunks, selected):
    if chunk_size < 1:
        raise ValueError("positive chunk size required")
    output.mkdir(parents=True, exist_ok=True)
    for name in ("E19TablesBase.lean","E19PaletteWord.lean"):
        (output / name).write_bytes((HERE / name).read_bytes())
    accepted = tuple(sorted(set(selected)))
    if not accepted or any(d not in range(18) for d in accepted):
        raise ValueError("depth must be between 0 and 17")
    order_bytes = (data / "orders.bin").read_bytes()
    if len(order_bytes) % 11:
        raise ValueError("invalid order width")
    orders = [list(order_bytes[p:p+11]) for p in range(0,len(order_bytes),11)]
    if not all(sorted(order) == list(range(11)) for order in orders):
        raise ValueError("invalid stored order")
    encoded_orders = [pack(x,11) for x in orders]
    for w,o in zip(encoded_orders,orders):
        assert unpack(w,11,11)==(o,0)
    oblocks=[encoded_orders[i:i+chunk_size] for i in range(0,len(orders),chunk_size)]
    lines = ["import E19TablesBase","","namespace E19Data",""]
    keys = []
    for i, block in enumerate(oblocks):
        key=f"orderChunk{i:03}"; keys.append(key)
        lines.append(f"def {key} : Array Nat := {arr(block)}")
    lines += ["","def orderWords : Array Nat := wordArray ["+", ".join(keys)+"]",
              "def orders : Array (List Nat) := orderWords.map (digits 11 11)",
              "def orderAt (i : Nat) : List Nat := (orderWords[i]?.map (digits 11 11)).getD []",
              "","end E19Data"]
    save(output/"E19OrderTable.lean",lines)
    receipt = {"format":"low d radix-165 state digits, then d radix-11 colors, then the label index",
               "chunk_size":chunk_size,"orders":len(orders),"inputs":{"orders.bin":digest(order_bytes)},"layers":[]}
    for d in accepted:
        suffix=f"{d:02}"; lname=f"layer-{d}.bin"; cname=f"color-{d}.bin"
        raw=(data/lname).read_bytes(); colors=(data/cname).read_bytes()
        if len(raw)%18 or len(colors)!=(len(raw)//18)*(4+d):
            raise ValueError(f"different state and witness lengths at {d}")
        receipt["inputs"][lname]=digest(raw);receipt["inputs"][cname]=digest(colors)
        words=[]
        for i in range(len(raw)//18):
            state=list(raw[18*i:18*i+d]); p=(4+d)*i
            palette=list(colors[p+4:p+4+d]); label=unpack_from("<I",colors,p)[0]
            if sorted(set(state))!=state or label>=len(orders):
                raise ValueError(f"invalid record {d}/{i}")
            word=pack(state,165)+(165**d)*(pack(palette,11)+(11**d)*label)
            recovered,hi=unpack(word,165,d); cols,lab=unpack(hi,11,d)
            if (recovered,cols,lab)!=(state,palette,label):
                raise ValueError(f"roundtrip mismatch at {d}/{i}")
            words.append(word)
        if len(set(words))!=len(words):
            raise ValueError(f"duplicate fused record at depth {d}")
        blocks=[words[i:i+chunk_size] for i in range(0,len(words),chunk_size)]
        lines=["import E19TablesBase","","namespace E19Data",""]; names=[]
        for i, block in enumerate(blocks):
            key=f"words{suffix}_{i:03}"; names.append(key)
            lines.append(f"def {key} : Array Nat := {arr(block)}")
        lines += ["",f"def blocks{suffix} : List (Array Nat) := ["+", ".join(names)+"]",
                  f"def words{suffix} : Array Nat := wordArray blocks{suffix}",
                  f"def states{suffix} : Array E19Enum.State := stateArray {d} words{suffix}",
                  f"def witnesses{suffix} : Array (Nat × List Nat) := witnessArray {d} words{suffix}",
                  "","end E19Data"]
        save(output/f"E19Layer{suffix}.lean",lines)
        if proof_chunks:
            for i,key in enumerate(names):
                name=f"E19Palette{suffix}_{i:03}"; p=output/(name+".lean")
                save(p,["import E19PaletteWord",f"import E19Layer{suffix}","","namespace E19Data","",
                   "set_option maxRecDepth 500000 in","set_option maxHeartbeats 0 in",
                   f"theorem {key}_ok : {key}.toList.all (wordOK {d}) = true := by decide +kernel",
                   f"#print axioms {key}_ok","","end E19Data"])
            names_thm=[k+"_ok" for k in names]
            proof=[f"import E19Palette{suffix}_{i:03}" for i in range(len(names))]
            proof += ["","namespace E19Data","",
                      f"theorem words{suffix}_all_ok : words{suffix}.toList.all (wordOK {d}) = true := by",
                      f"  simp [words{suffix}, wordArray, blocks{suffix}, List.all_append, "+", ".join(names_thm)+"]",
                      "","end E19Data"]
            save(output/f"E19PaletteLayer{suffix}.lean",proof)
        receipt["layers"].append({"depth":d,"rows":len(words),"chunks":len(blocks)})
    if accepted==tuple(range(18)):
        lines=["import E19OrderTable"]+[f"import E19Layer{d:02}" for d in accepted]+["","namespace E19Data",""]
        for name,typ in [("states","Array E19Enum.State"),("witnesses","Array (Nat × List Nat)")]:
            lines.append(f"def {name} : Nat → {typ}")
            lines.extend(f"  | {d} => {name}{d:02}" for d in accepted)
            lines+=["  | _ => #[]",""]
        lines+=["end E19Data"]
        save(output/"E19Tables.lean",lines)
    receipt["rows"]=sum(l["rows"] for l in receipt["layers"])
    receipt["outputs"]={p.name:digest(p.read_bytes()) for p in sorted(output.glob("*.lean"))}
    (output/"table-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("data",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--chunk-size",type=int,default=128)
    ap.add_argument("--proof-chunks",action="store_true")
    ap.add_argument("--layers",type=int,nargs="+",default=list(range(18)))
    args=ap.parse_args()
    result=make(args.data,args.output,args.chunk_size,args.proof_chunks,args.layers)
    print(result["rows"],"rows;",len(result["outputs"]),"Lean modules")
