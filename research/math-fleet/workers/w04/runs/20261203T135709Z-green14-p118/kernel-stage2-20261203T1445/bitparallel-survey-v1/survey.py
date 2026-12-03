"""Complete the eight independent residuals and also run one pooled breadth-first schedule."""
import collections
import datetime
import hashlib
import json
import lzma
from pathlib import Path
import platform
import sys
import time
import zlib

HERE=Path(__file__).resolve().parent
V1=HERE.parent/"bitparallel-v1"
sys.path.insert(0,str(V1))
from adaptive import BOARD, branch_point, extract, transpose
from packed import N, pack, propagate, row_reference, unpack

BLOCK=8192
def sha(buf):return hashlib.sha256(buf).hexdigest()
def path_hash(p):return sha(p.read_bytes())
def measure(timer,k,fn,*args):
    start=time.process_time_ns()
    result=fn(*args)
    timer[k]+=time.process_time_ns()-start
    return result

def byte_sizes(data):
    return {"raw":len(data),"zlib9":len(zlib.compress(data,9)),"xz6":len(lzma.compress(data,preset=6)),"sha256":sha(data)}

def run(items,tag,sample_mode):
    dirs=HERE/"traces";dirs.mkdir(exist_ok=True)
    by_id={r["leaf"]:r for r in items}
    queue=[]
    hints={k:bytearray() for k in by_id}
    topology={k:bytearray() for k in by_id}
    legacy={k:bytearray() for k in by_id}
    for leaf,row in by_id.items():
        red=sum(1<<q for q in row["red"]);blue=BOARD^sum(1<<q for q in row["possible"])
        assert not red&blue;queue.append((leaf,red,blue,0))
    cp=collections.Counter();levels=[];depth=0;batches=[];samples=[];start=time.perf_counter();total_cpu=time.process_time()
    while queue:
        nxt=[];closed=split=0
        for off in range(0,len(queue),BLOCK):
            block=queue[off:off+BLOCK];width=len(block)
            states=[(r,b,i) for _,r,b,i in block]
            source_r,source_b=measure(cp,"transpose_into_lane_planes",transpose,states)
            p0,p1=measure(cp,"pack_input",pack,source_r,width),measure(cp,"pack_input",pack,source_b,width)
            alive,rm,bm,sweeps=measure(cp,"packed_propagate",propagate,width,p0,p1)
            r2,b2=measure(cp,"unpack_output",unpack,rm,width),measure(cp,"unpack_output",unpack,bm,width)
            unique = len({(r,b) for _,r,b,_ in block})
            represented=sorted({leaf for leaf,_,_,_ in block})
            check=(not samples and ((sample_mode=="individual" and width>=16 and unique>=16) or (sample_mode=="pool" and len(represented)>=2 and width>=512 and unique>=512)))
            if check:
                ra,rr,rb,rs=measure(cp,"independent_reference",row_reference,width,source_r,source_b)
                assert (alive,r2,b2)==(ra,rr,rb)
                samples.append({"depth":depth,"offset":off,"width":width,"unique_input_states":unique,"distinct_leaves":represented,
                                "survivors":alive.bit_count(),"all_output_colors_and_alive_match":True,"packed_sweeps":sweeps,"row_sweeps":rs})
            branches=0
            for lane,(leaf,oldr,oldb,idx) in enumerate(block):
                mask=1<<lane
                if not alive&mask:
                    legacy[leaf].append(ord('x'));topology[leaf].append(0);closed+=1
                    continue
                r,b=measure(cp,"extract_child_state",extract,r2,mask),measure(cp,"extract_child_state",extract,b2,mask)
                assert not r&b and r&oldr==oldr and b&oldb==oldb
                x=measure(cp,"select_branch_point",branch_point,r,b,idx,by_id[leaf]["planner"]["plan_by_split_index"])
                assert 0<=x<N and not ((r|b)>>x&1)
                first=(leaf,r|1<<x,b,2*idx+1);second=(leaf,r,b|1<<x,2*idx+2)
                assert (first[1]^second[1])==(first[2]^second[2])==(1<<x)
                nxt.extend((first,second));hints[leaf].append(x);topology[leaf].append(1);legacy[leaf].extend((ord('s'),x));split+=1;branches+=1
            assert alive.bit_count()==branches
            batches.append({"depth":depth,"offset":off,"lanes":width,"unique_states":unique,"distinct_leaf_count":len(represented),"sweeps":sweeps,"split":branches,"closed":width-branches})
        assert closed+split==len(queue) and len(nxt)==2*split
        levels.append({"depth":depth,"lanes":len(queue),"split":split,"closed":closed,"next_lanes":len(nxt)})
        queue=nxt;depth+=1
        assert depth<=N+1
    finished_native_wall=time.perf_counter()-start;finished_native_cpu=time.process_time()-total_cpu
    assert samples
    traces={}
    for leaf in by_id:
        h,t,c=bytes(hints[leaf]),bytes(topology[leaf]),bytes(legacy[leaf])
        ns=len(h);n=len(t);assert n==2*ns+1 and ns==sum(t)
        topology_bits=bytearray((n+7)//8)
        for j,val in enumerate(t):topology_bits[j//8]|=val<<(j%8)
        pair=bytes(topology_bits)+h
        traces[leaf]={"split_lanes":ns,"closed_lanes":n-ns,"total_lanes":n,"full_bfs_trace":byte_sizes(c),"hints_only":byte_sizes(h),"bit_topology_plus_hints":byte_sizes(pair)}
        if len(items)==1:
            (dirs/f"{leaf}.hints.bin").write_bytes(h)
            (dirs/f"{leaf}.topology.bin").write_bytes(topology_bits)
            (dirs/f"{leaf}.hints.xz").write_bytes(lzma.compress(h,preset=6))
    total=sum(b["lanes"] for b in batches);total_sweeps=sum(b["sweeps"] for b in batches);lane_sweeps=sum(b["sweeps"]*b["lanes"] for b in batches)
    result={"block_width_limit":BLOCK,"logical_strategy":"adaptive-v1, physical width equals active batch population up to limit","leaf_ids":list(by_id),
      "source_hashes":{p.name:path_hash(p) for p in [HERE/"survey.py",V1/"adaptive.py",V1/"packed.py",HERE/"selection.json"]},
      "state_receipt_hashes":{i:path_hash(HERE/f"state-{i}.json") for i in by_id},"batch_count":len(batches),"total_lanes":total,"total_sweeps":total_sweeps,
      "lane_sweeps":lane_sweeps,"max_batch_lanes":max(b['lanes'] for b in batches),"occupancy_over_nominal_slots":total/(len(batches)*BLOCK),
      "sampled_heterogeneous_reference":samples,"all_live_lanes_have_both_complementary_children":True,"queue_empty":True,"per_leaf":traces,"level_stats":levels,"batch_stats":batches,
      "timing_cpu_seconds":{k:v/1e9 for k,v in cp.items()},"native_wall_seconds_with_reference":finished_native_wall,"native_cpu_seconds_with_reference":finished_native_cpu,
      "unattributed_cpu_seconds":finished_native_cpu-sum(cp.values())/1e9,"completed_at":datetime.datetime.now(datetime.timezone.utc).isoformat(),"python":platform.python_version()}
    (HERE/f"result-{tag}.json").write_text(json.dumps(result,indent=2)+"\n")
    print(tag,"lanes",total,"splits",sum(t['split_lanes'] for t in traces.values()),"sweeps",total_sweeps,"lane-sweeps",lane_sweeps,"peak batch",result["max_batch_lanes"],"cpu",round(finished_native_cpu,3),flush=True)
    return result

def main():
    sel=json.loads((HERE/"selection.json").read_text())
    items=[json.loads((HERE/f"state-{i}.json").read_text()) for i in sel["leaves"]]
    alone={}
    for row in items:
        leaf=row["leaf"]
        alone[leaf]=run([row],str(leaf),"individual")["per_leaf"][leaf]
    pool=run(items,"pooled","pool")["per_leaf"]
    assert pool==alone
    for leaf in (1152,1343):
        prev=json.loads((V1/f"adaptive-{leaf}-b128-double.json").read_text())["result"]
        assert prev["coverage_transcript_sha256"]==alone[leaf]["full_bfs_trace"]["sha256"]
    print("pooled/individual transcripts identical for every leaf; existing 128-wide transcripts identical for two original fixtures",flush=True)
if __name__=="__main__":main()
