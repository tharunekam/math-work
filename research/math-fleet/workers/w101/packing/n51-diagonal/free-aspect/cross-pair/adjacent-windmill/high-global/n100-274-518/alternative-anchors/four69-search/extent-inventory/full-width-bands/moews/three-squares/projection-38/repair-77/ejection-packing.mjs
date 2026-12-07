function ejectionPacking(S,L,source,missing,covers,pack,verify,seed,clusters,iterations) {
 let rand=seed>>>0;const rng=()=>{rand=(Math.imul(1664525,rand)+1013904223)>>>0;return rand/4294967296;},select=n=>Math.floor(rng()*n);
 const elements=source.map(([k,x,y,width,height])=>({k,x,y,width,height})),b=source.map((_,i)=>1n<<BigInt(i)),masks=covers.map(x=>BigInt('0x'+x));
 const out={clusters,iterations,seed,evaluated:0,seeds:[],best:null,full:null};const sort=(a,b)=>b.pieces.length-a.pieces.length||b.area-a.area;
 function retain(result,info){if(!result.pieces.some(p=>p.k===missing))return;const obj={...result,info};if(!out.best||sort(obj,out.best)<0){verify(L,S,obj.pieces,obj.area===S*S);out.best=obj;}const deficit=L.filter(k=>!obj.pieces.some(p=>p.k===k)).join(',');if(obj.pieces.length>=L.length-1&&!out.seeds.some(s=>s.deficit===deficit)){out.seeds.push({deficit,...obj});}if(obj.pieces.length===L.length)out.full=obj;}
 for(let c=0;c<clusters&&!out.full;c++){const removed=masks[select(masks.length)],w=missing+select(2),h=2*missing+1-w,critX=[0,S-w],critY=[0,S-h];for(const t of elements){for(const u of[t.x,t.x+t.width,t.x-w,t.x+t.width-w])if(u>=0&&u+w<=S)critX.push(u);for(const v of[t.y,t.y+t.height,t.y-h,t.y+t.height-h])if(v>=0&&v+h<=S)critY.push(v);}
 const x=critX[select(critX.length)],y=critY[select(critY.length)],anchor={k:missing,x,y,width:w,height:h},pinned=[],fraction=.25+.74*rng();
 for(let i=0;i<elements.length;i++){const p=elements[i],clash=x<p.x+p.width&&p.x<x+w&&y<p.y+p.height&&p.y<y+h;if(!(b[i]&removed)&&!clash&&rng()<fraction)pinned.push(p);}pinned.push(anchor);
 let parents=null;for(let j=0;j<iterations&&!out.full;j++){const order=L.map(k=>[k,(.3+rng()*.8)*k]).sort((a,b)=>b[1]-a[1]).map(r=>r[0]);let choices=[],mode=select(4);
 if(parents&&j%7!==0){const pd=parents;for(let i=0;i<order.length;i++)order[i]=pd.order[i];choices=pd.choices.slice();mode=pd.mode;if(rng()<.75){const a=select(order.length),b=select(order.length);[order[a],order[b]]=[order[b],order[a]];}else mode=select(4);}
 for(let g=0;g<(j%3)+1;g++)choices[L[select(L.length)]]=select(8);const genome={order,choices,mode},r=pack(L,S,genome,pinned);out.evaluated++;if(!parents||sort(r,parents.r)<=0||rng()<.02)parents={...genome,r};retain(r,{cluster:c,trial:j,pinned:pinned.map(z=>z.k),seed});}
 }
 return out;
}
export {ejectionPacking};
