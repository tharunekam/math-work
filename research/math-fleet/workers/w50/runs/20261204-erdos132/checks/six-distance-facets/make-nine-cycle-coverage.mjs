// Derive every numerical witness directly from six forbidden Gram words. No external pattern tables are used.
// A folder argument writes the 64 small Lean proof pages and their final join.
import assert from "node:assert/strict";
import { mkdirSync, writeFileSync } from "node:fs";
import { join as joinPath } from "node:path";
function nineCycleCover() {
  const bad=["001121023401330","001121033304404","001120231323240","001121033304414","0011023342","0011012230"];
  function pair(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
  function permutations(a){if(!a.length)return [[]];return a.flatMap((x,i)=>permutations(a.filter((_,j)=>j!==i)).map(v=>[x,...v]));}
  function word(n,values,vs){let r=[];for(let a=0;a<vs.length;a++)for(let b=a+1;b<vs.length;b++)r.push(+values[pair(n,vs[a],vs[b])]);return r;}
  function normalize(v){let c=0,k=0,lookup=[-1,-1,-1,-1,-1];for(const x of v){if(lookup[x]<0)lookup[x]=c++;k=5*k+lookup[x];}return k;}
  function pack(tag,fields){return fields.reduceRight((acc,v)=>16n*acc+BigInt(v),0n)*8n+BigInt(tag);}
  const ix={5:[],6:[],7:[]};
  for(let m=0;m<512;m++){const vs=Array.from({length:9},(_,i)=>i).filter(j=>(m>>j)&1);if(!(vs.length in ix))continue;
    ix[vs.length].push({vs,sk:[0,1,2,3,4,5,6,7,8].filter(z=>!vs.includes(z)),pos:word(9,Array.from({length:36},(_,i)=>i),vs)});}
  const index={5:new Map(),6:new Map()};
  bad.forEach((w,id)=>{const n=(1+Math.sqrt(1+8*w.length))/2;
    for(const p of permutations(Array.from({length:n},(_,i)=>i))){
      const t=word(n,w,p),key=normalize(t);if(!index[n].has(key))index[n].set(key,{id,p,t});}
  });
  function solve(v){for(const {pos,sk} of ix[7]){let mask=0;for(const h of pos)mask|=1<<v[h];
      if(mask<31){let missing=0;while(mask>>missing&1)missing++;return pack(0,[...sk,missing]);}}
    for(const n of [6,5])for(const {vs,pos} of ix[n]){const obs=pos.map(k=>v[k]),found=index[n].get(normalize(obs));if(!found)continue;
      const {id,p,t}=found,sites=Array(n),map=[];for(let i=0;i<n;i++)sites[p[i]]=vs[i];
      for(let j=0;j<t.length;j++)map[t[j]]=obs[j];return pack(id+1,[...sites,...map]);}
    throw Error("uncovered assignment");
  }
  function rank(m,k){return k===4?4:k-1+(m<k?1:0);}
  const certificates=[],counts=Array(7).fill(0);let backwards=0,ascending=0;
  for(let raw=0;raw<262144;raw++){const om=Array.from({length:9},(_,i)=>(raw>>2*i)&3);
    const good=om.every((a,i)=>a<=om[(i+1)%9]+1);let check=true;for(let q=0;q<9;q++){
      let prev=-1;for(let k=1;k<=4;k++){const a=rank(om[(q+9-k)%9],k);if(a<=prev)check=false;prev=a;}
    }
    if(check)backwards++;if(good)ascending++;
    if(check!==good)throw Error("backward chains disagree with gaps");if(!good)continue;
    const v=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const d=j-i;v.push(d<=4?rank(om[i],d):rank(om[j],9-d));}
    const code=solve(v);counts[Number(code%8n)]++;certificates.push([raw,code.toString()]);
  }
  return {bad,backwards,ascending,counts,certificates};
}
const {bad,backwards,ascending,counts,certificates}=nineCycleCover();
assert.deepEqual([backwards,ascending,certificates.length],[19684,19684,19684]);
assert.deepEqual(counts,[2701,5986,1078,7852,741,1186,140]);
console.log(JSON.stringify({raw: 262144, backwards, ascending, certificate_counts:counts, obstructions:bad}));
if(process.argv[2]) {
  const dir=process.argv[2];mkdirSync(dir,{recursive:true});
  const scope="Erdos132.NineCycleCover";
  const answers=new Map(certificates);
  const groups=[];
  function join(names){if(names.length===1)return names[0];const n=names.length/2;return "(join "+join(names.slice(0,n))+" "+join(names.slice(n))+")";}
  for(let g=0;g<64;g++){
    const name="NineCycleRows"+String(g).padStart(2,"0"),part=[],decls=[];
    for(let j=0;j<16;j++){
      const start=4096*g+256*j,rows=[];
      for(let k=0;k<256;k++)if(answers.has(start+k))rows.push(answers.get(start+k));
      const theorem="block"+String(g*16+j).padStart(4,"0");
      part.push("private theorem "+theorem+" : Works "+start+" 256 :=\n  sound "+start+" 256 ["+rows.join(",")+"] (by decide)");
      decls.push(theorem);
    }
    const group="segment"+String(g).padStart(2,"0");
    const code="import NineCycleCoverCore\n\nnamespace "+scope+"\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0\n\n"+part.join("\n\n")+"\n\ntheorem "+group+" : Works "+4096*g+" 4096 := "+join(decls)+"\nend "+scope+"\n#print axioms "+scope+"."+group+"\n";
    writeFileSync(joinPath(dir,name+".lean"),code);groups.push([name,group]);
  }
  const result=groups.map(([n])=>"import "+n).join("\n")+"\n\nnamespace "+scope+"\ntheorem all_nine_cycles : Works 0 262144 := "+join(groups.map(x=>x[1]))+"\nend "+scope+"\n#print axioms "+scope+".all_nine_cycles\n";
  writeFileSync(joinPath(dir,"NineCycleComplete.lean"),result);
}
