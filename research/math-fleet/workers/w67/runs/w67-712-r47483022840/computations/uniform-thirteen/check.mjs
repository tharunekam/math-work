// Exact arc feasibility by incompatible pairs of independently optimal rows.
export function testFamilies(words,n,score,certificateSink) {
  const lim=1<<n, full=lim-1, first=s=>31-Math.clz32(s&-s);
  const pop=new Uint8Array(lim);for(let i=1;i<lim;i++)pop[i]=pop[i>>1]+(i&1);
  let nodes=0, maxnodes=0, idx=-1, hit=[], counts={};
  const cached=new Int32Array(n*lim), seen=new Int32Array(n*lim);
  for(let index=0;index<words.length;index++){
    const word=words[index],bad=new Uint16Array(n*n);
    let t=0,edges=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
      const x=word.charCodeAt(t++);if(x===48)continue;if(x!==49)throw Error("bad input");
      edges++;bad[i*n+j]|=1<<k;bad[i*n+k]|=1<<j;bad[j*n+i]|=1<<k;
      bad[j*n+k]|=1<<i;bad[k*n+i]|=1<<j;bad[k*n+j]|=1<<i;
    }
    if(t!==word.length)throw Error("length");
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
      if((bad[i*n+j]>>k&1)&&(bad[i*n+j]&bad[i*n+k]&bad[j*n+k]))throw Error("tetrahedron");
    counts[edges]=(counts[edges]||0)+1;
    const tag=index+1;
    function optimal(i,s) {
      const p=i*lim+s;
      if(!s)return 0;if(seen[p]===tag)return cached[p];
      const j=first(s),left=s&(s-1),include=optimal(i,left&~bad[i*n+j])+lim+(1<<j);
      const skip=optimal(i,left);
      const best=(include>>n)>(skip>>n)||((include>>n)===(skip>>n)&&pop[bad[i*n+j]]%2===0)?include:skip;
      seen[p]=tag;cached[p]=best;return best;
    }
    const available=Array.from({length:n},(_,i)=>full^(1<<i));
    const goal=score-2*edges;let visits=0;
    const tape=certificateSink?[]:null;
    function branch(){
      visits++;let total=0;
      const opt=available.map((s,i)=>optimal(i,s));
      for(const h of opt)total+=h>>n;
      if(total<goal){if(tape)tape.push(0);return false;}
      let ai=-1,aj=-1,priority=-1;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
        if(!(opt[i]>>j&1)||!(opt[j]>>i&1))continue;
        const loss=(opt[i]>>n)+(opt[j]>>n)-(optimal(i,available[i]^(1<<j))>>n)-(optimal(j,available[j]^(1<<i))>>n);
        const rank=100*loss+pop[bad[i*n+j]&available[i]]+pop[bad[j*n+i]&available[j]];
        if(rank>priority){priority=rank;ai=i;aj=j;}
      }
      if(ai<0){hit.push({index,edges,arcs:total,rows:opt.map(x=>x&full)});return true;}
      if(tape)tape.push(1+ai*n+aj);
      available[ai]^=1<<aj;if(branch())return true;available[ai]^=1<<aj;
      available[aj]^=1<<ai;if(branch())return true;available[aj]^=1<<ai;
      return false;
    }
    const feasible=branch();if(certificateSink){if(feasible)throw Error('feasible orientation has no refutation');certificateSink(index,tape);}
    nodes+=visits;if(visits>maxnodes){maxnodes=visits;idx=index;}
  }
  return {n,score,counts,nodes,maxnodes,heaviest:idx,hits:hit};
}
import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
const here=dirname(fileURLToPath(import.meta.url));
const sha=x=>createHash('sha256').update(x).digest('hex');
const source=readFileSync(fileURLToPath(import.meta.url));
const packet12=readFileSync(join(here,'../fourteen/order12.json.gz'));
const order12=JSON.parse(gunzipSync(packet12));
const raw13=gunzipSync(execFileSync('tar',['-xOf',join(here,'ordinary173-source.tar'),'verified13.masks.gz'],{maxBuffer:32*1024*1024}));
if(sha(raw13)!=='1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7')throw Error('unexpected 173-edge roster');
const size173=[];
for(let p=0;p<raw13.length;p+=36){
  let word='';for(let j=0;j<286;j++)word+=(raw13[p+(j>>3)]>>(j&7))&1;
  size173.push(word);
}
const size174=readFileSync(join(here,'ordinary174.txt'),'utf8').trim().split(/\s+/);
export const cases=[[order12.s12e134,12,319,134,4881],[size173,13,405,173,13577],[size174,13,405,174,138]];
function witness(){
  const blocks=[0,0,0,0,1,1,1,1,2,2,2,2,2];let ordered=0;
  const arc=(i,j)=>(blocks[i]+1)%3===blocks[j];
  const accepted=(i,j,k)=>[[i,j,k],[j,k,i],[k,i,j]].every(([a,b,c])=>
    !(arc(a,b)&&arc(a,c))&&(arc(a,b)||arc(b,a)||arc(a,c)||arc(c,a)));
  for(let i=0;i<13;i++)for(let j=0;j<13;j++)for(let k=0;k<13;k++){
    ordered+=+accepted(i,j,k);
    for(let l=0;l<13;l++)if(accepted(i,j,k)&&accepted(i,j,l)&&accepted(i,k,l)&&accepted(j,k,l))throw Error('invalid four positions');
  }
  if(ordered!==1212)throw Error('numerator');
  return {blocks:[4,4,5],ordered,quadruples:13**4};
}
if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
const batches=cases.map(([words,n,threshold,e,count])=>{
  if(words.length!==count)throw Error('incomplete roster');
  const out=testFamilies(words,n,threshold);
  if(out.counts[e]!==count||out.hits.length)throw Error(JSON.stringify(out));
  return {...out,input_sha256:sha(words.join('\n')+'\n')};
});
console.log(JSON.stringify({source_sha256:sha(source),node:process.version,roster12_sha256:sha(packet12),batches,witness:witness(),maximum:'1212/2197'}));
}
