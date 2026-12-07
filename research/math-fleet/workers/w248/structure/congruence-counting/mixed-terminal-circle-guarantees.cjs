'use strict';
// A finite answer means that the lower bounds rule out P<T whenever T
// is at most that answer. Infinity means the proposed split is impossible.
function circleGuarantee(n,k,ring,L){
 const h=ring[k]<0?Infinity:ring[k];
 if(h<=k)return {bound:Infinity,reason:'mixed'};
 const options=[];
 for(const D of [k+1,k+2]){
  if(h<Infinity&&Math.min(k+2,h)!==D||h===Infinity&&D<Math.min(k+2,L+1))continue;
  let terminal=0,preceding=0,tail=0,negative=0,far=null;
  for(let e=0;e<ring.length;e++){
   const height=ring[e]<0?Infinity:ring[e],lower=Math.min(height,L+1);
   if(Math.min(e+2,lower)>D){far=e;break;}
   const weight=(e===0||2*e===n)?1:2;
   for(const shift of [0,2]){
    const lo=Math.min(e+shift,lower),hi=Math.min(e+shift,height);
    if(lo>=D-1)tail+=weight;
    if(lo===D){terminal+=weight;if(shift===2&&e)negative+=weight;}
    if(lo===D-1&&hi===D-1)preceding+=weight;
   }
  }
  if(far!==null){options.push({D,far});continue;}
  const negLow=Math.min(k+2,h,L+1),posLow=Math.min(k,h,L+1);
  if(negLow<D){terminal+=2;negative+=2;if(negLow<D-1)tail+=2;}
  if(k===D-1&&posLow<D-1){preceding+=2;tail+=2;}
  const P=preceding+4*negative,U=tail+4*negative;
  options.push({D,T:terminal,P,U,guarantee:Math.max(terminal-1,P,Math.floor(U/2))});
 }
 if(!options.length)throw Error('unclassified diameter '+[n,k]);
 return {bound:Math.min(...options.map(z=>z.guarantee??Infinity)),options};
}
function monotoneFrame(ring){
 let cutoff=Infinity;
 for(let e=0;e<ring.length;e++){const h=ring[e];if(h>=0&&h<=e)cutoff=Math.min(cutoff,Math.ceil((e+h)/2));}
 return cutoff;
}
module.exports={circleGuarantee,monotoneFrame};
