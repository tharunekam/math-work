"use strict";
/*
At F13=161, r_i=37+s_i, where the nonnegative slacks sum to two.
Suppose H=10 and E=171. The largest twelve-point ordinary deletion M
lies between ceil(10*171/13)=132 and 171-37=134. An M=134 deletion
removes an uncovered regular point. At M=133, the E133/H9 exclusion
implies the removed point is uncovered, has s=1, and leaves E133/H10.

An uncovered new vertex creates 66 pairs in its link. Exactly 171-M
must be ordinary. The rest come from old outgoing arcs based at its
predecessors and from pairs of its outgoing neighbours. Each of the
twelve old vertices must end with signed degree 37 plus its remaining
nonnegative slack. The first verifier uses these conditions as row
bounds; the second independently matches exact integer vectors for
every allowed distribution of the remaining slack.

Input packet 4d2a665321a292efda4e3bcd55653710a338ca9e holds 96
E134/H10 directions and 13,915 E133/H10 directions.
*/

function extend134(packet) {
 const n=12,full=4095,pc=new Uint8Array(4096);for(let b=1;b<=full;b++)pc[b]=pc[b>>1]+(b&1);
 const verts=Array.from({length:n},(_,i)=>i);
 const triples=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples.push([a,b,c]);
 const summary={parents:0,directions:0,pairs:0,matching:0,tetraFree:0,matchingDegrees:0,perParent:[]};
 for(const parent of packet.positive){
  const {word,rows}=parent;if(word.length!==220||[...word].filter(c=>c==="1").length!==134)throw Error("Bad E134 parent");
  const ordinary=triples.filter((_,i)=>word[i]==="1"),stat={index:parent.index,directions:0,eligible:0,free:0,regular:0};
  for(const out of rows){
   stat.directions++;const sizes=out.map(m=>pc[m]),cost=new Uint8Array(4096);
   for(let m=1;m<=full;m++)cost[m]=cost[m&(m-1)]+sizes[31-Math.clz32(m&-m)];
   let holes=0;const signed=Array(12).fill(0);
   for(let j=0;j<triples.length;j++){const t=triples[j],m=t.reduce((b,x)=>b|1<<x,0),fork=t.some(v=>(out[v]&m)===(m^(1<<v)));
     if(fork&&word[j]==="1")throw Error("Root fork is ordinary");if(!fork&&word[j]!=="1")holes++;
     for(const x of t)signed[x]+=word[j]==="1"?1:fork?0:-1;
   }if(holes!==10)throw Error("Expected ten holes");
   for(let a=0;a<=full;a++){const complement=full^a,missing=29-cost[a];if(missing<0)continue;
     const base=Array(n).fill(0);for(const i of verts)if(a&(1<<i)){base[i]|=out[i];for(const j of verts)if(out[i]&(1<<j))base[j]|=1<<i;}
     for(let b=complement;;b=(b-1)&complement){
       if(pc[b]*(pc[b]-1)===2*missing){stat.eligible++;
         const absent=base.map((u,i)=>u|(b&(1<<i)?b^(1<<i):0));
         if(ordinary.every(([x,y,z])=>(absent[x]&((1<<y)|(1<<z)))||(absent[y]&(1<<z)))){
           stat.free++;if(signed.every((r,i)=>r+11-pc[absent[i]]>=37))stat.regular++;
         }
       }
       if(!b)break;
     }
   }
  }
  summary.parents++;summary.directions+=stat.directions;summary.matching+=stat.eligible;summary.tetraFree+=stat.free;summary.matchingDegrees+=stat.regular;summary.perParent.push(stat);
 }
 summary.pairs=summary.directions*3**n;return summary;
}

function restoreUncovered(packet,rootEdges){
 const n=12,N=4096,all=N-1,need=171-rootEdges,pairForks=66-need,pc=new Uint8Array(N);
 for(let x=1;x<N;x++){let v=x;while(v){pc[x]++;v&=v-1;}}
 const triples=[],verts=Array.from({length:n},(_,i)=>i);for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)triples.push([i,j,k]);
 const per=[];let nword=0,ndir=0,correct=0,degreeMatches=0,legal=0;
 for(const parent of packet.positive){
  const edges=triples.filter((_,i)=>parent.word[i]==="1");
  if(edges.length!==rootEdges)throw Error("Ordinary input count");
  let work=0,degrees=0,success=0;
  for(const out of parent.rows){
   ndir++;const inc=verts.map(j=>verts.reduce((m,i)=>m|(((out[i]>>j)&1)<<i),0)),cost=out.map(x=>pc[x]);let holes=0,r=Array(12).fill(0);
   if(verts.some(i=>out[i]&(inc[i]|(1<<i))))throw Error("Invalid input arc pair");
   for(let t=0;t<220;t++){const [i,j,k]=triples[t];
    const fork=(out[i]&(1<<j))&&(out[i]&(1<<k))||(out[j]&(1<<i))&&(out[j]&(1<<k))||(out[k]&(1<<i))&&(out[k]&(1<<j));
    if(fork&&parent.word[t]==="1")throw Error("Fork on ordinary triple");
    const w=parent.word[t]==="1"?1:fork?0:-1;holes+=Number(w<0);r[i]+=w;r[j]+=w;r[k]+=w;
   }if(holes!==10)throw Error("Expected H10");
   const sums=new Uint8Array(N);for(let m=1;m<N;m++)sums[m]=sums[m&(m-1)]+cost[31-Math.clz32(m&-m)];
   // Enumerate the old points which send an arc to the new point. The degrees
   // of the new row and old row determine the total number of attached forks.
   for(let I=0;I<N;I++){const left=pairForks-sums[I];if(left<0)continue;
    for(let d=0;d<=12-pc[I];d++)if(d*(d-1)===2*left){
      let required=0,permitted=0,bad=false;
      const before=r.map((x,j)=>x-26-pc[I&inc[j]]-((I>>j&1)?cost[j]:0));
      for(let j=0;j<12;j++){const cap=before[j];if(cap<0){bad=true;break;}

        // The other twelve slacks are nonnegative and total 2−(need−37).
        if(cap>39-need)required|=1<<j;
        if(!(I&(1<<j))&&cap>=d-1)permitted|=1<<j;
      }
      // Count the full matching degree class combinatorially, before applying
      // any vertex test. This count is independent of tetrahedron avoidance.
      let count=1;for(let j=0;j<d;j++)count=count*(12-pc[I]-j)/(j+1);work+=count;
      if(bad||(required&~permitted)||pc[required]>d||pc[permitted]<d)continue;
      let extras=permitted^required;
      for(let sub=extras;;sub=(sub-1)&extras){
       const O=required|sub;if(pc[O]===d&&before.every((x,j)=>x-(O&(1<<j)?d-1:0)>=0)){
        degrees++;
        function fork(a,b){return !!((O&(1<<a))&&(O&(1<<b))||(I&(1<<a))&&(out[a]&(1<<b))||(I&(1<<b))&&(out[b]&(1<<a)));}
        if(edges.every(([a,b,c])=>fork(a,b)||fork(a,c)||fork(b,c)))success++;
       }
       if(!sub)break;
      }
    }
   }
  }
  per.push({index:parent.index,directions:parent.rows.length,matched:work,degreeMatches:degrees,legal:success});nword++;correct+=work;degreeMatches+=degrees;legal+=success;
 }
 return {nword,ndir,correct,degreeMatches,legal,per};
}

function priceVectors(input,rootEdges){
 const V=12,L=1<<V,pow=Array.from({length:V},(_,i)=>16**i),bit=(m,j)=>(m>>j)&1;
 const pop=Array(L).fill(0),code=Array(L).fill(0);
 for(let m=1;m<L;m++){const i=31-Math.clz32(m&-m);pop[m]=1+pop[m&(m-1)];code[m]=pow[i]+code[m&(m-1)];}
 const oldSlack=2-(171-rootEdges-37),extra=[];
 if(oldSlack===1)for(let i=0;i<V;i++)extra.push([i,-1,pow[i]]);
 else if(oldSlack===2)for(let i=0;i<V;i++)for(let j=i;j<V;j++)extra.push([i,j,pow[i]+pow[j]]);
 else throw Error("Unexpected boundary stratum");
 const table=new Map();
 for(let O=0;O<L;O++){
   const d=pop[O];if(d*(d-1)/2>66-(171-rootEdges))continue;
   for(const [i,j,x] of extra){const val=(d-1)*code[O]+x;
     if(!table.has(val))table.set(val,[]);table.get(val).push([O,i,j]);}
 }
 const T=[];for(let i=0;i<V;i++)for(let j=i+1;j<V;j++)for(let k=j+1;k<V;k++)T.push([i,j,k]);
 let dirs=0,eligible=0,valid=0,lookups=0,dictHits=0;const per=[];
 for(const parent of input.positive){let ac=0,ok=0;const E=T.filter((_,i)=>parent.word[i]==="1");
   if(E.length!==rootEdges)throw Error("Incorrect root");
   for(const rows of parent.rows){
     dirs++;const degree=rows.map(v=>pop[v]),old=Array(V).fill(0),pred=Array(V).fill(0);
     for(let i=0;i<V;i++)for(let j=0;j<V;j++)if(bit(rows[i],j))pred[j]|=1<<i;
     let holes=0;for(let t=0;t<T.length;t++){const [a,b,c]=T[t];const fork=(bit(rows[a],b)&&bit(rows[a],c))||(bit(rows[b],a)&&bit(rows[b],c))||(bit(rows[c],a)&&bit(rows[c],b));if(fork&&parent.word[t]==="1")throw Error("Bad direction");const w=parent.word[t]==="1"?1:fork?0:-1;if(w===-1)holes++;old[a]+=w;old[b]+=w;old[c]+=w;}if(holes!==10)throw Error("Hole count");
     const capacity=old.map(r=>r-26);if(capacity.some(a=>a<0))continue;
     const target=capacity.reduce((s,c,i)=>s+c*pow[i],0),vec=rows.map((mask,i)=>code[mask]+degree[i]*pow[i]),packed=new Float64Array(L);
     for(let I=0;I<L;I++){if(I)packed[I]=packed[I&(I-1)]+vec[31-Math.clz32(I&-I)];lookups++;const yes=table.get(target-packed[I]);if(!yes)continue;
       for(const [O,a,b] of yes){if(O&I)continue;dictHits++;
         // Integer digit checks are repeated separately: packed addition is
         // a necessary lookup and carries can never create a false rejection.
         let same=true;for(let j=0;j<V;j++){const used=bit(I,j)*degree[j]+pop[pred[j]&I]+bit(O,j)*(pop[O]-1)+Number(j===a)+Number(j===b);
           if(used!==capacity[j]){same=false;break;}}if(!same)continue;
         ac++;function hit(x,y){return bit(O,x)&&bit(O,y)||bit(I,x)&&bit(rows[x],y)||bit(I,y)&&bit(rows[y],x);}
         if(E.every(([x,y,z])=>hit(x,y)||hit(x,z)||hit(y,z)))ok++;
       }
     }
   }
   eligible+=ac;valid+=ok;per.push([parent.index,ac,ok]);
 }
 return {parents:input.positive.length,dirs,lookups,dictHits,eligible,valid,per};
}

function tenHoleDegreeDeck() {
 const q11=[89,91,92,93,94,95,94,94,93,93,92];
 const signed12=[120,121,121,123,123,123,124,124,124,123,124];
 const result=[];
 function local(v,all){
   const h=v.h, s=v.s, others=all.slice();others.splice(others.indexOf(v),1);
   let states=Array(2*h+1).fill(-10000);states[0]=0;
   for(const w of others){
     const a=w.h,low=Math.max(0,h+a-10),high=Math.min(h,a),next=Array(2*h+1).fill(-10000);
     for(let j=0;j<states.length;j++)if(states[j]>-1000)for(let b=low;b<=high&&j+b<=2*h;b++){
       // 11 potential triples contain a fixed pair. Its signed codegree
       // is at most 11−2b, since at least b of those triples are holes.
       const u=Math.min(11-2*b,q11[10-h-a+b]-87+s+w.s);next[j+b]=Math.max(next[j+b],states[j]+u);
     }
     states=next;
   }return states[2*h]-(74+2*s);
 }
 function run(slacks){
   const types=[],freq={raw:0,deletion:0,pairs:0};let unmarked=0;
   function recurse(i,sum){
     if(i===13){if(sum!==30)return;freq.raw++;
       if(types.some(x=>124-x.s>signed12[10-x.h]))return;freq.deletion++;
       const d=types.map(v=>local(v,types));if(d.some(x=>x<0))return;freq.pairs++;
       result.push({vertices:types.map(v=>[v.s,v.h]),pairBudget:d});return;
     }
     const s=slacks[i],lower=Math.max(0,2-s,i&&s===slacks[i-1]?types[i-1].h:0);
     for(let h=lower;h<=Math.min(10,30-sum);h++){types.push({s,h});recurse(i+1,sum+h);types.pop();}
   }
   recurse(0,0);return freq;
 }
 const first=run(Array(12).fill(0).concat([2])),second=run(Array(11).fill(0).concat([1,1]));return {singleSpecial:first,twoSpecials:second,profiles:result};
}

const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function replay(dir) {
 const read=name=>JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"));
 const a=read("e134-h10.json"),manifest=read("e133-h10.json");
 const b={positive:manifest.entries.flatMap(({offset})=>read("e133-"+String(offset).padStart(4,"0")+".json"))};
 for(const [edges,parents,words,directions,count] of [[134,a,48,96,1216512],[133,b,1694,13915,305448165]]){
  const direct=restoreUncovered(parents,edges),other=priceVectors(parents,edges);
  assert.deepEqual([direct.nword,direct.ndir,direct.correct,direct.degreeMatches,direct.legal],[words,directions,count,0,0]);
  assert.deepEqual([other.parents,other.dirs,other.eligible,other.valid],[words,directions,0,0]);
  console.log(JSON.stringify({rootEdges:edges,parents:words,directions,correctCount:count,exactDegreeMatches:0}));
 }
 const raw=extend134(a);assert.deepEqual([raw.matching,raw.tetraFree],[1216512,0]);
 const deck=tenHoleDegreeDeck();assert.deepEqual([deck.singleSpecial.pairs,deck.twoSpecials.pairs],[16,30]);
 assert.equal(Math.min(...deck.profiles.map(p=>p.vertices.filter(([s,h])=>s===0&&h===2).length)),5);
 console.log("Maximum deletion 132. At least five regular vertices of hole degree two.");
}
if(require.main===module)replay(process.argv[2]||path.join(__dirname,"parents"));
module.exports={extend134,restoreUncovered,priceVectors,tenHoleDegreeDeck,replay};
