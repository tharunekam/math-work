'use strict';
function gradePentagonCollision(f,root,type,K,F,boxes,makeField){
 const E=makeField(f,K,F,boxes,root),{C,zero,one,add,sub,mul,sq,neg,sign,I}=E,k=E.reduce([K.k]),two=C(2);
 const dot=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),minus=(p,q)=>p.map((x,i)=>sub(x,q[i])),scale=(p,c)=>p.map(x=>mul(x,c)),sum=(p,q)=>p.map((x,i)=>add(x,q[i])),perp=p=>[neg(mul(k,p[1])),p[0]];
 const base=[0,1,2,3,4].map(i=>K.pg(i,false,1n).map(E.reduce)),pins=base.concat(type.map(i=>K.pg(i,true,1n).map(E.reduce))),old=[];
 const t=E.reduce([K.Z,K.C(1)]);if(sign(t)===0||sign(sub(sq(t),one))===0)return {special:true};
 for(const p of K.K.map(E.reduce)){if(!sign(p))throw Error('unexpected zero chord');if(!old.some(q=>!sign(sub(p,q))))old.push(p);}
 const n=old.length;if(n<5)throw Error('more than three free hues');const oldIV=old.map(E.at),anchors=pins.map(q=>q.map(E.at)),pos=[],cases=[],primaries=[];
 const isquare=x=>{const z=I.mul(x,x);if(z[0]<0n)z[0]=0n;return z;},dist=(p,q)=>I.add(isquare(I.sub(p[0],q[0])),I.mul(E.at(k),isquare(I.sub(p[1],q[1]))));
 function colors(vals){const sorted=vals.map((iv,i)=>[iv,i]).sort(([x],[y])=>x[0]<y[0]?-1:x[0]>y[0]?1:0),cs=Array(vals.length);let high=null,n=0;for(const [v,i] of sorted){if(high===null||v[0]>high){n++;high=v[1];}else if(v[1]>high)high=v[1];cs[i]=n-1;}return cs;}
 function insert(pt){const iv=E.enclose(pt),sp=anchors.map(p=>dist(p,iv));if(new Set(colors([...oldIV,...sp])).size>8)return;
   if(pos.some(x=>x.iv.every((a,i)=>I.overlap(a,iv[i]))&&E.same(x.pt,pt)))return;
   pos.push({pt,iv});cases.push(sp);}
 const plain=q=>({o:q,dir:[zero,zero],rad:zero,den:one});for(const q of pins)insert(plain(q));if(pos.length!==8)throw Error('eight distinct anchors required');
 function lineCircle(M0,e,d,P,h){const A=dot(d,d),v=minus(M0,scale(P,e)),B=dot(v,d),D=sub(sq(B),mul(A,sub(dot(v,v),mul(h,sq(e))))),ds=sign(D);if(ds<0)return;const o=minus(scale(M0,A),scale(d,B)),den=mul(e,A);insert({o,dir:d,rad:D,den});if(ds)insert({o,dir:d.map(neg),rad:D,den});}
 // Every nonaxial point sees five distinct distances to the unit pins, so at least two are old.
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){const P=base[i],Q=base[j],v=minus(P,Q),e=mul(two,dot(v,v)),direction=perp(v);for(const h of old)for(const s of old)lineCircle(scale(v,sub(s,h)),e,direction,P,h);}
 for(const axis of base){
  for(const P of pins)for(const h of old)lineCircle([zero,zero],one,axis,P,h);
  // With all spokes fresh, a scaled pin repeats an original-pin spoke. Distinct radii
  // imply that the equidistance line cannot be the radial axis.
  for(const P of pins.slice(5))for(const Q of base){const den=mul(two,dot(axis,minus(P,Q)));if(!sign(den))continue;insert({o:scale(axis,sub(dot(P,P),dot(Q,Q))),dir:[zero,zero],rad:zero,den});}
 }
 insert(plain([zero,zero]));
 const vals=oldIV.slice(),ed=Array.from({length:pos.length},()=>[]);for(let i=0;i<pos.length;i++)for(let j=0;j<i;j++){ed[i][j]=vals.length;vals.push(dist(pos[i].iv,pos[j].iv));}
 const lab=colors(vals);for(let i=0;i<pos.length;i++)for(let j=0;j<i;j++)ed[i][j]=lab[ed[i][j]];
 const known=new Set(lab.slice(0,n));if(known.size!==n)throw Error('increase old-label precision');
 let max=8,nodes=0,large=0;const rarity={};function search(chosen,start,set){nodes++;max=Math.max(max,chosen.length);
  if(chosen.length>=17){large++;const counts=new Map();for(let i=0;i<chosen.length;i++)for(let j=0;j<i;j++){const z=ed[chosen[i]][chosen[j]];counts.set(z,(counts.get(z)||0)+1);}const low=[...counts.values()].filter(v=>v<=chosen.length).length;rarity[low]=(rarity[low]||0)+1;}
  for(let i=start;i<pos.length;i++){if(chosen.length+pos.length-i<Math.min(max+1,17))break;const h=new Set(set);for(const j of chosen)h.add(ed[i][j]);if(h.size<=8)search([...chosen,i],i+1,h);}
 }search([0,1,2,3,4,5,6,7],8,known);return {old:n,individual:pos.length,nodes,max,large,intervalRare:rarity};
}
module.exports={gradePentagonCollision};
