import {readFileSync} from "node:fs";

function fitOrientations(labels, order, secondary, side, seed) {
  const n=order.length, width=labels.length, ranks=new Int16Array(width),endsX=new Int16Array(width),endsY=new Int16Array(width);
  const pathsX=new Uint32Array(width),pathsY=new Uint32Array(width);
  for(let i=0;i<n;i++)ranks[secondary[i]]=i;
  function evaluate(xBits,yBits) {
    let xmax=0,ymax=0,cx=0,cy=0;
    for(let a=0;a<n;a++){
      const i=order[a],bit=1<<i;let x=0,y=0,px=0,py=0;
      for(let b=0;b<a;b++){
        const j=order[b];
        if(ranks[j]<ranks[i]){if(endsX[j]>x){x=endsX[j];px=pathsX[j]}}
        else if(endsY[j]>y){y=endsY[j];py=pathsY[j]}
      }
      endsX[i]=x+labels[i]+Number(Boolean(xBits&bit));
      endsY[i]=y+labels[i]+Number(Boolean(yBits&bit));
      pathsX[i]=px|bit;pathsY[i]=py|bit;
      if(endsX[i]>xmax){xmax=endsX[i];cx=pathsX[i]}
      if(endsY[i]>ymax){ymax=endsY[i];cy=pathsY[i]}
    }
    return [xmax,ymax,cx,cy];
  }
  const all=order.reduce((m,i)=>m|(1<<i),0);let nodes=0;
  function visit(ones,zeros){
    ++nodes;const min=evaluate(ones,zeros);if(min[0]>side||min[1]>side)return null;
    const filled=(seed&~zeros)|ones, cur=evaluate(filled,all^filled);
    if(cur[0]<=side&&cur[1]<=side)return filled;
    const hor=cur[0]>side, path=hor?cur[2]:cur[3];
    let flags=path & (hor?filled:~filled) & ~(ones|zeros) & all;
    while(flags){
      const b=flags&-flags;flags^=b;
      let out=hor?visit(ones,zeros|b):visit(ones|b,zeros);
      if(out!==null)return out;
      if(hor)ones|=b;else zeros|=b;
    }
    return null;
  }
  const mask=visit(0,0);return {mask,nodes};
}

function twoReinsertions(a,targets){
 const ks=a.board.map(row=>row[0]),base=a.best,seed=base.rotation.reduce((v,b,i)=>v+(b<<i),0), sides=134;
 const out={positive:null,counts:[]};
 function placements(order,k){let opts=[];for(let i=0;i<=order.length;i++){let o=order.slice();o.splice(i,0,k);opts.push(o)}return opts}
 for(let [i,j] of targets){let P=base.p.filter(k=>k!==i&&k!==j),Q=base.q.filter(k=>k!==i&&k!==j), partial=0,mid=0,trials=0,nodes=0,miss=0;
 let v0=fitOrientations(ks,P,Q,sides,seed);nodes+=v0.nodes;
 if(v0.mask!==null){for(const p of placements(P,i))for(const q of placements(Q,i)){
   let v=fitOrientations(ks,p,q,sides,seed);partial++;nodes+=v.nodes;if(v.mask===null)continue;mid++;
   const p2=placements(p,j),q2=placements(q,j);
   for(const x of p2){for(const y of q2){const z=fitOrientations(ks,x,y,sides,v.mask);trials++;nodes+=z.nodes;if(z.mask!==null){out.positive={keys:ks,p:x,q:y,mask:z.mask};break}}if(out.positive)break}
   if(out.positive)break;
 }}
 out.counts.push([ks[i],ks[j],partial,mid,trials,nodes]);if(out.positive)break;
 }
 return out;
}

const dir=new URL("./",import.meta.url);
const raw=JSON.parse(readFileSync(new URL("near-134-packed.json",dir),"utf8")).allTilesIn135;
const ref=JSON.parse(readFileSync(new URL("n39-two-order-reinsertions.json",dir),"utf8"));
const a={board:raw.placed,best:raw.order},keys=raw.orderLabels;
const rotation=a.best.rotation.reduce((m,b,i)=>m+(b<<i),0), keep=(p,i,j)=>p.filter(k=>k!==i&&k!==j);
const survivors=[];
for(let i=0;i<keys.length;i++)for(let j=i+1;j<keys.length;j++) {
  if(fitOrientations(keys,keep(a.best.p,i,j),keep(a.best.q,i,j),134,rotation).mask!==null)survivors.push([i,j]);
}
const result=twoReinsertions(a,survivors);
if(result.positive||JSON.stringify(result.counts)!==JSON.stringify(ref.rows))throw Error("disagreement with receipt");
console.log(JSON.stringify({twoLabelChoices:keys.length*(keys.length-1)/2,eligible:survivors.length,secondInsertions:result.counts.reduce((n,row)=>n+row[4],0),witness:result.positive}));
