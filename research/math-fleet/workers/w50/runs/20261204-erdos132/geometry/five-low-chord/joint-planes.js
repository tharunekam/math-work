'use strict';
function jointLowChordPlanes(K,R,start,stop,solve,grade) {
 const q=R.list,out={start,stop,pairs:0,words:0,counts:{},max:0,open:[]};
 for(let i=start;i<Math.min(stop,q.length);i++)for(let j=i+1;j<q.length;j++){
  out.pairs++;const first=q[i].words.length<=q[j].words.length?q[i]:q[j],other=first===q[i]?q[j]:q[i];
  for(const w of first.words){out.words++;const r=solve(K,first.plane,other.plane,w);if(r.type==='lowerRank')throw Error('duplicate exact planes');
   out.counts[r.type]=(out.counts[r.type]||0)+1;if(r.type!=='finite')continue;
   const t=grade(r);if(t)out.max=Math.max(out.max,t.n);else out.open.push([i,j,w]);
  }
 }
 return out;
}
module.exports={jointLowChordPlanes};
