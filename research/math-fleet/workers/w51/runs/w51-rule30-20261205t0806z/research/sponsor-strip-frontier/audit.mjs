import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {dirname,join} from "node:path";

function auditFrontier(table,transitions,paths) {
  function assert(c,msg){if(!c)throw new Error(msg)}
  function rightStep(state,letter,outside,width) {
    let bits=0;
    for(let cell=0;cell<width;cell++){
      const left=cell===0?letter:(state>>(cell-1))&1;
      const center=(state>>cell)&1;
      const right=cell+1===width?outside:(state>>(cell+1))&1;
      bits|=(left^(center|right))<<cell;
    }
    return bits;
  }
  let layer=[{q:0,code:1,word:""}],total=0,transitionCount=0;
  const rows=[];
  const consumed=new Set();
  for(let n=1;n<=11;n++){
    const next=[];
    let blocked=0;
    for(const {q,code,word} of layer)for(const bit of [0,1]){
      transitionCount++;
      const state=transitions[bit][q];
      if(state<35){next.push({q:state,code:2*code+bit,word:word+bit});continue}
      const pair=table[code];
      assert(bit===0&&pair!==0,"missing physical fork at "+word+bit);
      consumed.add(code);blocked++;
      for(let expected=0;expected<=1;expected++){
        let s=expected===0?pair%256:(pair>>8)%256;
        for(const b of "111111111"+word)s=rightStep(s,+b,0,20);
        assert((s&1)===expected,"invalid width20 fork "+word);
      }
    }
    rows.push({length:n,accepted:next.length,minimal_rejections:blocked});total+=blocked;layer=next;
  }
  assert(consumed.size===total&&table.filter(x=>x!==0).length===total&&total===387,"unused or duplicated fork");
  const witness="010011111110";
  for(const [offset,steps] of paths.entries()){
    const k=6+offset,states=2**k,word="111111111"+witness;
    let reached=new Set(Array.from({length:states},(_,i)=>i));
    let failed=[];
    for(const [i,b] of [...word].entries()){
      const mask=[...reached].reduce((sum,s)=>sum|(1n<<BigInt(s)),0n);
      const next=new Set(),first=new Set();
      for(const s of reached){first.add(s&1);for(const z of [0,1])next.add(rightStep(s,+b,z,k))}
      const after=[...next].reduce((sum,s)=>sum|(1n<<BigInt(s)),0n);
      const row=steps[i],val=first.size===1?[...first][0]:null;
      assert(BigInt(row.input)===mask&&BigInt(row.next)===after&&row.first_col===val&&row.letter===+b,"width path mismatch "+k+"/"+i);
      if(i>=9&&b==="0"&&first.size===2)failed.push(i-9);
      reached=next;
    }
    assert(JSON.stringify(failed)===JSON.stringify(k===6?[11]:[]),"width fails on unexpected positions");
  }
  return {rows,visited_dfa_edges:transitionCount,distinct_obstructions:total,deterministic_width20_trajectories:2*total,witness,exact_width6_and_width7_updates:42,wide_accepts:true,narrow_first_failed_tail_index:11};
}

const dir=dirname(fileURLToPath(import.meta.url));
const sponsor=readFileSync(process.argv[2],"utf8");
if(createHash("sha256").update(sponsor).digest("hex")!=="5f753a65c66501999a4c9f2c330a593aa135735b9fd022462ea99d4fc5ccad2c")throw Error("unexpected Rule30LongRunTails source");
const transitions=[0,1].map(bit=>JSON.parse(sponsor.match(new RegExp("def minDfa35Next"+bit+" : List Nat := (\\[[^\\]]+\\])"))[1]));
const proof=readFileSync(join(dir,"W51SponsorStripFrontier.lean"),"utf8");
const table=JSON.parse("["+proof.split("private def pairs : Array Nat := #[")[1].split("]")[0]+"]");
const paths=JSON.parse(readFileSync(join(dir,"paths.json"),"utf8"));
console.log(JSON.stringify(auditFrontier(table,transitions,paths),null,2));
