// Necessary pencil condition for a candidate geometric line in an F3^7 translation space.
// The 2184 points outside a three-point line split into 91 plane blocks of 24 points.
export function prepareLinePencils(g,physical,known) {
 const {n,sub,rep,opp}=g,F=physical.length/n,inside=Array.from({length:F},()=>[]),ordered=Array.from({length:n},()=>[]),D=new Int16Array(n).fill(-1);
 for(const [d,t]of known){if(D[d]>=0&&D[d]!==t)throw Error('different compulsory signed assignments');D[d]=D[opp[d]]=t;}
 for(let f=0;f<F;f++){const o=f*n,q=inside[f];for(let x=0;x<n;x++)if(physical[o+x]===1){for(const y of q){ordered[sub(x,y)].push(o+y);ordered[sub(y,x)].push(o+x);}q.push(x);}}
 return {inside,ordered,D,physical};
}

export function screenOneLinePencil(g,ledger,d,t) {
 const {n,add,sub,rep,opp}=g,{inside,ordered,D,physical}=ledger;
 const line=[0,d,sub(t,d)],isLine=x=>x===line[0]||x===line[1]||x===line[2],table=new Int16Array(D);
 const arms=t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d];if(new Set(line).size!==3||new Set(arms).size!==(t?3:1))throw Error('invalid assumed line');
 for(const a of arms){if(table[a]>=0&&table[a]!==t)return {kind:'opposite assigned signed lines',axis:a,old:table[a],proposed:t};table[a]=table[opp[a]]=t;}
 const uf=new Uint16Array(n),weight=new Uint16Array(n).fill(1),points=[],seen=new Uint8Array(n);for(let i=0;i<n;i++)uf[i]=i;
 function root(x){while(uf[x]!==x){uf[x]=uf[uf[x]];x=uf[x];}return x;}
 function join(x,y){if(x===y)return false;if(isLine(x)||isLine(y))throw Error('nonexternal pencil branch');const a=root(x),b=root(y);if(a===b)return false;const [small,big]=weight[a]<weight[b]?[a,b]:[b,a];uf[small]=big;weight[big]+=weight[small];for(const p of[x,y])if(!seen[p]){seen[p]=1;points.push(p);}return true;}
 const owners=new Map();for(let j=1;j<3;j++)for(let i=0;i<j;i++){const l=line[i];for(const code of ordered[sub(line[j],l)]){const f=code/n|0,w=sub(l,code%n),key=f*n+w;if(owners.has(key))continue;let u=-1;for(const x of inside[f]){const a=add(x,w);if(isLine(a))continue;if(u<0)u=a;else join(u,a);}if(u<0)throw Error('a compulsory plane lacks a point off the claimed line');owners.set(key,[f,w,u]);}}
 for(const l of line)for(let a=1;a<n;a++)if(a===rep[a]&&table[a]>=0){for(const x of [add(l,a),sub(l,a)]){if(isLine(x))continue;const z=sub(table[a],add(l,x));if(isLine(z))return {kind:'two lines through the same pair',l,x,z,other_sum:table[a]};join(x,z);}}
 let parts;for(;;){parts=new Map();for(const x of points){const h=root(x);if(!parts.has(h))parts.set(h,[]);parts.get(h).push(x);}
  for(const Q of parts.values())if(Q.length>24)return {kind:'25 compulsory points outside a line in the same 27-point plane',points:Q.slice(0,25)};
  let changed=false;for(const Q of parts.values())for(let i=1;i<Q.length;i++)for(let j=0;j<i;j++){const s=table[sub(Q[i],Q[j])];if(s<0)continue;const z=sub(s,add(Q[i],Q[j]));if(!isLine(z)&&join(Q[i],z))changed=true;}
  if(!changed)break;
 }
 for(const [f,w,u]of owners.values()){const Q=parts.get(root(u))||[u];for(const x of Q)if(physical[f*n+sub(x,w)]===2)return {kind:'pencil identifies an exterior point as a plane member',fragment:f,translation:w,positive_anchor:u,exterior:sub(x,w),block:Q};}
 return null;
}
