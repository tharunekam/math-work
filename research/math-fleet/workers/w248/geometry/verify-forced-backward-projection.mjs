function verifyFirstStep(q,j=2) {
 const m=33,u=10,n=q*m,mod=v=>(v%n+n)%n,enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 if(j!==2||q<1||n**4>=2**53)throw Error("numeric bounds");
 const vals=[[3,1,1,0],[2,3,1,1],[1,3,1,2],[0,1,1,3],[3,-1,-1,0],[2,-3,-1,1],[1,-3,-1,2],[0,-1,-1,3]];
 const matrix=v=>v.map((a,k)=>mod(m*a+(k%3===0?u:0)));
 const rows=new Map();for(let i=0;i<8;i++){const a=matrix(vals[i]),k=enc(...a);if(!rows.has(k))rows.set(k,{a,phases:[]});rows.get(k).phases.push(i);}
 const dec=k=>{let d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;return [(k-k%n)/n,k%n,c,d];};
 const nb=([a,b,c,d])=>[[a,mod(b+a),c,mod(d+c)],[a,mod(b-a),c,mod(d-c)],[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c]];
 const id=enc(1,0,0,1),depth=new Map([[id,0]]),count=new Map([[id,1]]);let layer=[id],actual=[];
 for(let h=1;h<=17;h++){const next=[];for(const id of layer)for(const w of nb(dec(id))){const t=enc(...w);
  if(!depth.has(t)){depth.set(t,h);count.set(t,0);next.push(t);}
  if(depth.get(t)===h)count.set(t,count.get(t)+count.get(id));}
  layer=next;if(h<=16)for(const id of layer){const [a,b,c,d]=dec(id);if(a%m===u&&b%m===0&&c%m===0&&d%m===u)actual.push([id,h]);}
 }
 if(actual.length!==rows.size||actual.some(([id,h])=>h!==16||!rows.has(id)))throw Error("incorrect marked fiber first-arrivals");
 for(const [id,r] of rows){r.geodesics=count.get(id);if(r.geodesics!==8*r.phases.length)throw Error("incorrect signed word count");
  r.neighbors=nb(r.a).map(v=>depth.get(enc(...v))??18);const inward=new Set();for(const i of r.phases){if(i===0||i===4){inward.add(2);inward.add(3);}else if(i<=3)inward.add(1);else inward.add(0);}
  if(r.neighbors.some((v,k)=>(v===15)!==inward.has(k)))throw Error("incorrect predecessor marks");
 }
 const exposed=new Map,centers=new Set([enc(u,0,0,u),enc(n-u,0,0,n-u)]);let closest=0;
 for(const {a} of rows.values())for(const e of [1,-1]){closest++;const x=a.map(v=>mod(e*v));for(const y of nb(x))if(depth.get(enc(...y))===17)exposed.set(enc(...y),y);}
 const bb=v=>(v% m+m)%m,baseIsCenter=z=>{const [a,b,c,d]=z.map(bb);return a===d&&(a===u||a===m-u)&&!b&&!c;};
 let forced=0;const witness=[];
 for(const y of exposed.values()){const preds=nb(y).filter(z=>depth.get(enc(...z))===16);if(!preds.length)throw Error("no signed predecessor");if(preds.every(baseIsCenter)){forced++;witness.push([y,preds]);}}
 if(q>=4&&(closest!==16||exposed.size!==32))throw Error("wrong outgoing set");
 if(q>=5&&forced!==24)throw Error("wrong forced congruence descents");
 return {q,n,nearestSignedOnBothFibers:closest,outward:exposed.size,allPredecessorsProjectUp:forced,witness};
}
console.log(JSON.stringify(Array.from({length:16},(_,i)=>verifyFirstStep(i+1))));
