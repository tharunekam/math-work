"""Reproduce the fixed 8192-lane diagnostic without storing any 1.8-million-bit input literals."""
import datetime
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/"bitparallel-v1"
sys.path.insert(0,str(BASE))
from packed import N, pack, propagate, row_reference, unpack

BASE_SHA = "51851d609e5a67e1624f090e5858fd6e5c6ee21228da7cb60d4b0f684f327ba4"
FIXTURE_SHA = "1c297a0ed9e162873a950388556ed53b2588a0349d4e65d0e401323378552c63"
BASE_W = 128
WIDE = 8192


def sha(data):
    return hashlib.sha256(data).hexdigest()


def repeat64(x):
    assert 0 <= x < 1<<BASE_W
    for step in (128,256,512,1024,2048,4096):
        x |= x<<step
    return x


def widen(m):
    def balanced(level, x):
        if x == 0:return 0
        if level == 0:return repeat64(x)
        num = 1 << (level-1)
        low = x & ((1 << (BASE_W*num))-1)
        high = x >> (BASE_W*num)
        return balanced(level-1,low) | (balanced(level-1, high)<<(WIDE*num))
    assert 0 <= m < 1<<(N*BASE_W)
    return balanced(8,m)


def matrix_encoding(m, width):
    return m.to_bytes(N*(width//8),"little")


def main():
    frozen=(BASE/"PackedPilot.lean").read_bytes()
    f=(BASE/"pilot-input.json").read_bytes()
    assert sha(frozen)==BASE_SHA and sha(f)==FIXTURE_SHA
    fixture=json.loads(f); nums={k:int(v,16) for k,v in fixture["raw"].items()}
    expected_base=(nums["expectedAlive"],nums["expectedRed"],nums["expectedBlue"],fixture["rounds"])
    assert propagate(BASE_W, nums["inputRed"], nums["inputBlue"]) == expected_base
    t=time.perf_counter()
    vals={k:(repeat64(v) if k=="expectedAlive" else widen(v)) for k,v in nums.items()}
    widen_seconds=time.perf_counter()-t
    dims={}
    for k,v in vals.items():
        old=nums[k]
        if k=="expectedAlive":
            b=v.to_bytes(WIDE//8,"little")
            assert b==old.to_bytes(BASE_W//8,"little")*64
        else:
            b=matrix_encoding(v,WIDE)
            oracle=b"".join(x.to_bytes(BASE_W//8,"little")*64 for x in unpack(old,BASE_W))
            assert b==oracle
            assert all(z==repeat64(x) for z,x in zip(unpack(v,WIDE),unpack(old,BASE_W)))
        dims[k]={"bits":v.bit_length(),"sha256_little_endian_fixed_width":sha(b)}
    expected=(vals["expectedAlive"],vals["expectedRed"],vals["expectedBlue"],fixture["rounds"])
    times=[]
    for _ in range(3):
        t=time.perf_counter();result=propagate(WIDE,vals["inputRed"],vals["inputBlue"]);times.append(time.perf_counter()-t)
        assert result == expected
    t=time.perf_counter()
    alive,rr,bb,sweeps=row_reference(WIDE,unpack(vals["inputRed"],WIDE),unpack(vals["inputBlue"],WIDE))
    assert (alive,pack(rr,WIDE),pack(bb,WIDE),sweeps)==expected
    reference_seconds=time.perf_counter()-t
    lean=frozen.decode().replace("import Lean.Elab.Tactic.Decide\n","").replace("namespace Green14PackedPilot","namespace Green14PackedWidePilot").replace("end Green14PackedPilot","end Green14PackedWidePilot")
    lean=lean.replace("private def width : Nat := 128","private def width : Nat := 8192")
    start=lean.index("set_option maxHeartbeats")
    inserted=(HERE/"widen-template.txt").read_text()
    lean=lean[:start]+inserted+"\n"+lean[start:]
    small="propagate 6 inputRed inputBlue = some ⟨expectedAlive,expectedRed,expectedBlue,6⟩"
    wide="propagate 6 (widen inputRed) (widen inputBlue) =\n      some ⟨repeatBlock expectedAlive, widen expectedRed, widen expectedBlue, 6⟩"
    assert small in lean
    lean=lean.replace(small,wide).replace("packedBatch","packedWideBatch")
    (HERE/"PackedWidePilot.lean").write_text(lean)
    info={"scope":"Same 128 logical lanes duplicated 64 times at each of the 218 board points. This checks wider operations, not additional mathematical branch coverage.",
          "original_source_sha256":BASE_SHA,"original_fixture_sha256":FIXTURE_SHA,"leaf":1152,"depth":9,"one_based_batch":10,"source_sha256":sha(lean.encode()),"source_bytes":len(lean.encode()),"sole_explicit_import":"Init.Data.Nat.Bitwise.Basic",
          "base_lanes":128,"copies":64,"width":WIDE,"board_points":N,"valid_lane_bit_index":"8192*q + 128*g + j maps to 128*q+j for 0<=q<218, 0<=g<64, 0<=j<128.","all_218_point_blocks_exact_for_all_four_board_fields":True,
          "fixed_width_metadata":dims,"native_rounds":sweeps,"surviving_lanes":alive.bit_count(),"closed_lanes":WIDE-alive.bit_count(),
          "full_pointwise_row_model_agrees":True,"native_widen_all_inputs_and_expected_outputs_seconds":widen_seconds,
          "native_packed_seconds":times,"native_packed_median_seconds":statistics.median(times),"native_reference_seconds":reference_seconds,
          "completed_at":datetime.datetime.now(datetime.timezone.utc).isoformat()}
    (HERE/"native-wide.json").write_text(json.dumps(info,indent=2)+"\n")
    print({k: info[k] for k in ("source_sha256","source_bytes","native_rounds","surviving_lanes","native_packed_median_seconds","native_reference_seconds")})

if __name__=="__main__":
    main()
