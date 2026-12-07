import {readFileSync} from "node:fs";
import {encodePacking,annealPair} from "../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/sequence-pair/order-packing.mjs";

function packFree67(side, order, mode, choices) {
  let free=[[0,0,side,side]];
  const placed=[],missed=[];
  for(let pos=0;pos<order.length;pos++){
    const k=order[pos];let best=null,value=Infinity;
    for(const [x,y,W,H] of free)for(let flip=0;flip<2;flip++){
      const w=k+flip,h=k+1-flip;
      if(w>W||h>H)continue;
      const a=W-w,b=H-h,short=Math.min(a,b),long=Math.max(a,b);
      let cost;
      if(mode===0)cost=short*1024+long;
      else if(mode===1)cost=(W*H-w*h)*8+short;
      else if(mode===2)cost=(y+h)*1024+x;
      else if(mode===3)cost=long*512+short;
      else cost=short*128+long+0.05*(x+y);
      cost+=((choices[pos]>>2)&1)?0.001*(y+x/side):0.001*(x+y/side);
      if((choices[pos]&1)===flip)cost-=0.00005;
      if(cost<value){value=cost;const dx=choices[pos]&8?W-w:0,dy=choices[pos]&16?H-h:0;best=[k,x+dx,y+dy,w,h];}
    }
    if(!best){missed.push(k);continue}
    placed.push(best);
    const [,x,y,w,h]=best,next=[];
    for(const r of free){const [X,Y,W,H]=r;
      if(X>=x+w||x>=X+W||Y>=y+h||y>=Y+H){next.push(r);continue}
      if(X<x)next.push([X,Y,x-X,H]);
      if(x+w<X+W)next.push([x+w,Y,X+W-x-w,H]);
      if(Y<y)next.push([X,Y,W,y-Y]);
      if(y+h<Y+H)next.push([X,y+h,W,Y+H-y-h]);
    }
    free=next.filter(([X,Y,W,H],i)=>!next.some(([a,b,c,d],j)=>j!==i&&a<=X&&b<=Y&&a+c>=X+W&&b+d>=Y+H&&(a!==X||b!==Y||c!==W||d!==H||j<i)));
  }
  const area=missed.reduce((s,k)=>s+k*(k+1),0);
  return {placed,missed,area};
}

function seedPacking208(input,steps,seed) {
  const pack=packFree67;
  let state=seed>>>0;function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)/4294967296}
  const side=input.complement.side,ks=input.complement.labels.slice().sort((a,b)=>b-a);
  const n=ks.length;let best=null,current=null;
  function draw(){const seq=ks.map(k=>[k,k*(0.55+0.9*rand())]).sort((a,b)=>b[1]-a[1]).map(a=>a[0]);const modes=seq.map(()=>rand()<0.7?Math.floor(rand()*8):Math.floor(rand()*32));return {seq,modes,kind:Math.floor(rand()*5)}}
  for(let i=0;i<steps;i++){let gen;if(i%180===0||!current){gen=draw();}else{let base=rand()<0.16?best:current;gen={seq:base.seq.slice(),modes:base.modes.slice(),kind:base.kind};const m=1+Math.floor(rand()*3);for(let a=0;a<m;a++){const p=Math.floor(rand()*n),q=Math.floor(rand()*n);const v=rand();if(v<0.47)[gen.seq[p],gen.seq[q]]=[gen.seq[q],gen.seq[p]];else if(v<0.68)gen.seq.splice(q,0,...gen.seq.splice(p,1));else gen.modes[p]=Math.floor(rand()*32)}if(rand()<0.035)gen.kind=Math.floor(rand()*5)}
    const r=pack(side,gen.seq,gen.kind,gen.modes),entry={...gen,...r};
    if(!best||r.area<best.area){best=entry;if(!r.area)break}
    const temp=200*(1-i%180/180)+3;
    if(!current||i%180===0||r.area<=current.area||rand()<Math.exp((current.area-r.area)/temp))current=entry;
  }
  return best;
}

const cases=JSON.parse(readFileSync(new URL("./two-boards-with-208.json",import.meta.url),"utf8"));
for(const c of cases){
 const side=c.complement.side;
 let best=seedPacking208(c,14000,80423+c.prefix),full=null;
 for(const extra of [6,4,2,0]){
   const trial={...c,complement:{...c.complement,side:side+extra}};
   const value=seedPacking208(trial,extra?7000:24000,800171+21*(c.prefix+extra));
   if(!extra && value.area<best.area)best=value;
   if(!value.area){full={side:side+extra,placed:value.placed};if(!extra)break;}
 }
 if(!full) throw Error("Failed to recover near-square arrangement");
 const keys=full.placed.map(row=>row[0]);let compact=null;
 for(let i=0;i<24;i++){
   const origin=encodePacking(full.placed,73+i),initial=i%3===0||!compact?origin:compact.best;
   const r=annealPair(keys,initial,{side,seed:11*side+i*1331,steps:50000,block:7000,heat:[2,6,3,9][i%4]});
   if(!compact||r.score<compact.score)compact=r;
   if(r.extents.every(x=>x<=side))break;
 }
 console.log(JSON.stringify({prefix:c.prefix,targetSide:side,missing:best.missed,allBox:compact.extents,full:compact.board},null,2));
}
