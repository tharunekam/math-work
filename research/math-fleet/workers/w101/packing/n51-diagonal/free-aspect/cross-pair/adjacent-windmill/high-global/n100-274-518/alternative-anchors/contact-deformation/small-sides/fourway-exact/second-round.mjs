export const findCrosses = (side,tiles) => {
 const corners=new Map();
 for(let i=0;i<tiles.length;i++){const [k,x,y,w,h]=tiles[i];for(const [u,v]of [[x,y],[x+w,y],[x,y+h],[x+w,y+h]]){if(u===0||v===0||u===side||v===side)continue;const key=u+","+v;corners.set(key,(corners.get(key)||0)+1);}}
 return [...corners].filter(([k,n])=>n===4).map(([key])=>key.split(",").map(Number));
};
export const search = function runSecondFourway(sources, program, fitSource, hallSource) {
 const fit=Function('return '+fitSource)(),hall=Function('return '+hallSource)(),allowed=Array.from({length:100},(_,i)=>i+1);
 const positives=new Map(),receipts=[],controls=[];
 for(const [idx,source] of sources.entries()){
  const [src,mask,,,tiles]=source.row,ps=tiles.map(q=>q.slice(1)),tp=ps.map(([x,y,w,h])=>[y,x,h,w]),crosses=source.crosses;
  for(let choice=0;choice<2**crosses.length;choice++){
   const cy=new Set(crosses.filter((p,j)=>!(choice>>j&1)).map(p=>p.join(','))),cx=new Set(crosses.filter((p,j)=>choice>>j&1).map(([x,y])=>y+','+x));
   const ly=Function('cutSet',program)(cy),lx=Function('cutSet',program)(cx);
   const A=ly.contactEquations(ps,src),B=lx.contactEquations(tp,src),Y=ly.horizontalSegments(ps,src),X=lx.horizontalSegments(tp,src);
   const control=fit({S:src,X,Y,opts:tiles.map(t=>[t[0]])},{limit:50000,capAnswers:1});if(!control.layouts.length)throw Error('positive control');controls.push([idx,choice,src,control.states]);
   for(const side of [118,166,250,274,350,470,518,530,562,574]){
    if(tiles.length*10100<side*side)continue;
    const a=ly.rationalCandidates(A,side,allowed),b=lx.rationalCandidates(B,side,allowed),opts=a.labels.map((r,i)=>r.filter(k=>b.labels[i].includes(k)));
    if(!a.frame||!b.frame||opts.some(r=>!r.length)||hall(opts)<tiles.length)continue;
    const z=fit({S:side,X,Y,opts},{limit:2000000,capAnswers:2000});receipts.push([idx,choice,side,z.states,z.capped,z.answerLimited,z.layouts.length]);
    for(const t of z.layouts){const hex=t.reduce((s,p)=>s|1n<<BigInt(p[0]-1),0n).toString(16);if(!positives.has(hex))positives.set(hex,[side,hex,idx,choice,t]);}
   }
  }
 }
 return {rows:[...positives.values()],receipts,controls};
};
