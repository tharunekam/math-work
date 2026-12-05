import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {cases,testFamilies} from '../uniform-thirteen/check.mjs';
const read=name=>readFileSync(new URL(name,import.meta.url));
function rowCaps(words,n,oldEdges,newEdges,totalArcs,b){
  const lim=1<<n, pc=new Uint8Array(lim);for(let i=1;i<lim;i++)pc[i]=pc[i>>1]+(i&1);
  const goal=totalArcs-(n-b),missingPairs=n*(n-1)/2-(newEdges-oldEdges);
  const feasible=[],byD={},slackHistogram={};
  for(let id=0;id<words.length;id++){
    const w=words[id],bb=new Uint16Array(n*n);let k=0,e=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++)if(w[k++]==='1'){e++;
      for(const [a,b,c] of [[i,j,l],[j,l,i],[l,i,j]]){bb[n*a+b]|=1<<c;bb[n*a+c]|=1<<b;}}
    if(e!==oldEdges)throw Error('wrong roster');
    const caps=[];
    for(let i=0;i<n;i++){
      const memo=new Map();function alpha(s){if(!s)return 0;const r=memo.get(s);if(r!==undefined)return r;
        let high=0,best=0;for(let m=s;m;m&=m-1){const j=31-Math.clz32(m&-m),q=pc[s&bb[i*n+j]];if(q>high){high=q;best=j;}}
        if(!high)return pc[s];
        const t=s^(1<<best);const v=Math.max(alpha(t),1+alpha(t&~bb[i*n+best]));memo.set(s,v);return v;}
      caps.push(alpha((lim-1)^(1<<i)));
    }
    caps.sort((a,b)=>b-a);let s=0,minimum=Infinity,ds=[];
    for(let d=0;d<=n-b;d++){
      const maxOutside=caps.slice(0,d+b).reduce((a,x)=>a+x,0);
      const need=d*(d-1)/2+Math.max(0,goal-maxOutside);
      minimum=Math.min(minimum,need);
      if(need<=missingPairs){ds.push(d);byD[d]=(byD[d]||0)+1;}
    }
    if(ds.length)feasible.push([id,ds,caps]);
    const x=missingPairs-minimum;slackHistogram[x]=(slackHistogram[x]||0)+1;
  }
  return {oldEdges,newEdges,totalArcs,blanks:b,parentArcs:goal,maxMissing:missingPairs,byD,slackHistogram,feasible};
}
function attachmentTest(words,ids,n,newEdges,oldEdges,totalArcs,blanks){
  const full=(1<<n)-1, W=full+1,pc=new Uint8Array(W),first=s=>31-Math.clz32(s&-s);
  for(let i=1;i<W;i++)pc[i]=pc[i>>1]+(i&1);
  const goal=totalArcs-n+blanks,holeBudget=n*(n-1)/2-(newEdges-oldEdges);
  const records=[];let candidates=0,totalNodes=0,withCandidate=0,feasibleRows=0,feasibleSubsets=0;
  for(const row of ids){
    const word=words[row],bad=new Uint16Array(n*n);let pos=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[pos++]==='1')
      for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]]){bad[a*n+b]|=1<<c;bad[a*n+c]|=1<<b;}
    const memo=Array.from({length:n},()=>new Map());
    function opt(i,s){if(!s)return 0;let m=memo[i].get(s);if(m!==undefined)return m;
      let j=first(s),t=s&(s-1),u=opt(i,t&~bad[i*n+j])+W+(1<<j),v=opt(i,t);
      m=(u>>n)>=(v>>n)?u:v;memo[i].set(s,m);return m;}
    const ds=Array.from({length:n},(_,i)=>full^(1<<i)),max=ds.map((s,i)=>opt(i,s)>>n);
    const sums=new Uint16Array(W);let calls=0,checked=0,admitted=0;const hits=[];
    for(let c=0;c<W;c++){
      if(c)sums[c]=sums[c&(c-1)]+max[first(c)];const d=pc[c]-blanks;
      if(d<0)continue;const needed=goal-holeBudget+d*(d-1)/2;
      if(sums[c]<needed)continue;
      checked++;
      function search(){
        calls++;const chosen=ds.map((s,i)=>opt(i,s));let all=0,part=0;
        for(let i=0;i<n;i++){all+=chosen[i]>>n;if(c>>i&1)part+=chosen[i]>>n;}
        if(all<goal||part<needed)return false;
        let p=-1,q=-1,highest=-1;
        for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
          if(!(chosen[i]>>j&1)||!(chosen[j]>>i&1))continue;
          const di=(chosen[i]>>n)-(opt(i,ds[i]^(1<<j))>>n),dj=(chosen[j]>>n)-(opt(j,ds[j]^(1<<i))>>n);
          const weight=50*(di+dj)+20*(di*(c>>i&1)+dj*(c>>j&1))+pc[ds[i]&bad[i*n+j]];
          if(weight>highest){highest=weight;p=i;q=j;}
        }
        if(p<0)return true;
        ds[p]^=1<<q;const l=search();ds[p]^=1<<q;if(l)return true;
        ds[q]^=1<<p;const r=search();ds[q]^=1<<p;return r;
      }
      if(search()){admitted++;hits.push(c);}
    }
    candidates+=checked;totalNodes+=calls;if(checked)withCandidate++;
    if(admitted){feasibleRows++;feasibleSubsets+=admitted;records.push([row,hits]);}
  }
  return {n,newEdges,oldEdges,totalArcs,blanks,goal,holeBudget,families:ids.length,candidates,withCandidate,totalNodes,feasibleRows,feasibleSubsets,records};
}
const dense = read('ordinary220.txt').toString().trim().split(/\s+/);
const high = testFamilies(dense,14,506);
if(dense.length!==286 || high.counts[220]!==286 || high.hits.length)throw Error('14-vertex roster discrepancy');
const parents={173:cases[1][0],174:cases[2][0]};
const table=JSON.parse(read('results.json')).rowCaps;
for(const [old,E,A,b,missing,forced,passing] of table){
  const t=rowCaps(parents[old],13,old,E,A,b);
  const maxSlack=Math.max(...Object.keys(t.slackHistogram).map(Number));
  if(t.maxMissing!==missing || missing-maxSlack!==forced || t.feasible.length!==passing)throw Error('row-cap discrepancy');
}
const lines=gunzipSync(read('../uniform-thirteen/independent-replay/results/n13-e173.tsv.gz')).toString().trim().split('\n');
const ids=lines.map(s=>s.split('\t')).filter(s=>Number(s[2])===57).map(s=>Number(s[0]));
const two=attachmentTest(parents[173],ids,13,219,173,68,2);
if(two.families!==1461 || two.totalNodes!==410721 || two.feasibleSubsets)throw Error('two-constraint discrepancy');
const blocks=[0,0,0,0,1,1,1,1,1,2,2,2,2,2];
const arc=(i,j)=>(blocks[i]+1)%3===blocks[j];
const accepted=(i,j,k)=>[[i,j,k],[j,k,i],[k,i,j]].every(([a,b,c])=>
  !(arc(a,b)&&arc(a,c))&&(arc(a,b)||arc(b,a)||arc(a,c)||arc(c,a)));
let ordered=0;for(let i=0;i<14;i++)for(let j=0;j<14;j++)for(let k=0;k<14;k++){
  ordered+=+accepted(i,j,k);
  for(let l=0;l<14;l++)if(accepted(i,j,k)&&accepted(i,j,l)&&accepted(i,k,l)&&accepted(j,k,l))throw Error('tetrahedron');
}
if(ordered!==1515)throw Error('balanced lower witness');
console.log(JSON.stringify({high,two,ordered,quadruples:14**4}));
