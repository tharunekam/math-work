function orderedThreeWalls(S,L,tiles,rule,solver,cap=25000){const walls=[1,2,3].map(d=>tiles.filter(q=>[q[1]===0,q[1]+q[3]===S,q[2]===0,q[2]+q[4]===S][d]).sort((a,b)=>a[d<2?2:1]-b[d<2?2:1]).map(q=>2*L.indexOf(q[0])+(q[d<2?3:4]>q[0]))),[right,bot,top]=walls,K=c=>L[c>>1],dim=c=>K(c)+(c%2),tan=c=>2*K(c)+1-dim(c);
 for(const u of walls)if(u.reduce((n,c)=>n+tan(c),0)!==S)throw Error('incomplete starting wall');const bc=right.find(a=>bot.some(b=>a>>1===b>>1)),tc=right.find(a=>top.some(b=>a>>1===b>>1));if(bc===undefined||tc===undefined||bc===tc)throw Error('right corner identities');
 function orders(row,first,last){const mid=row.filter(c=>c!==first&&c!==last),out=[];function perm(i){if(i===mid.length){out.push([first,...mid,last]);return;}for(let k=i;k<mid.length;k++){[mid[i],mid[k]]=[mid[k],mid[i]];perm(i+1);[mid[i],mid[k]]=[mid[k],mid[i]];}}perm(0);return out;}
 function shape(r,axis){let a=0;return r.map(c=>{const w=dim(c),h=tan(c),t=axis===1?[K(c),S-w,a,w,h]:[K(c),a,axis===2?0:S-w,h,w];a+=h;return t;});}
 const Rs=orders(right,bc,tc).map(u=>shape(u,1)),bl=bot.find(c=>c>>1===bc>>1),tl=top.find(c=>c>>1===tc>>1),used=new Set(walls.flatMap(r=>r.map(K))),free=L.filter(k=>!used.has(k));
 const out={corners:rule,raw:0,overlaps:0,physical:0,nodes:0,limits:[],answer:null};
 for(const b of bot)if(b!==bl)for(const t of top)if(t!==tl){if(rule&&!(K(b)===rule[0]&&K(t)===rule[1]))continue;const Bs=orders(bot,b,bl).map(v=>shape(v,2)),Ts=orders(top,t,tl).map(v=>shape(v,3));for(let i=0;i<Rs.length;i++)for(let j=0;j<Bs.length;j++)for(let k=0;k<Ts.length;k++){
 out.raw++;const pos=[],m=new Map();let bad=false;for(const z of Rs[i].concat(Bs[j],Ts[k])){if(m.has(z[0])){if(m.get(z[0]).join()!==z.join())throw Error('corner geometry mismatch');continue;}if(pos.some(v=>z[1]<v[1]+v[3]&&v[1]<z[1]+z[3]&&z[2]<v[2]+v[4]&&v[2]<z[2]+z[4])){bad=true;break;}pos.push(z);m.set(z[0],z);}
 if(bad){out.overlaps++;continue;}out.physical++;const z=solver(S,pos,free,cap);out.nodes+=z.nodes;if(z.limit)out.limits.push([K(b),K(t),i,j,k]);if(z.answer){out.answer=z.answer;return out;}
 }}return out;}
export {orderedThreeWalls};
