// Independent, translation-by-translation proof replay. Find every translate
// of a marked fragment containing two points of the proposed geometric line,
// then repeatedly close each external pencil block under known Steiner lines.
export function auditSignedPencil(g,physical,known,d,t) {
 const {n,add,sub,rep,opp}=g,L=[0,d,sub(t,d)],members=new Set(L),D=new Int16Array(n).fill(-1);
 const assignment=(q,s)=>{if(D[q]>=0&&D[q]!==s)return false;D[q]=D[opp[q]]=s;return true;};
 for(const[a,s]of known)if(!assignment(a,s))throw Error('old facts incompatible');
 for(const a of (t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d]))if(!assignment(a,t))return {kind:'opposite assigned signs'};
 const blocks=Array.from({length:n},(_,i)=>[i]),owner=Int16Array.from({length:n},(_,i)=>i),witnesses=[];
 const unite=(a,b)=>{let x=owner[a],y=owner[b];if(x===y)return false;if(blocks[x].length<blocks[y].length)[x,y]=[y,x];for(const j of blocks[y]){blocks[x].push(j);owner[j]=x;}blocks[y].length=0;return true;};
 for(let a=0;a<n;a++)if(!members.has(a))for(const v of L){const s=D[sub(a,v)];if(s<0)continue;const b=sub(s,add(a,v));if(members.has(b))return {kind:'claimed line intersects a different prescribed line twice'};unite(a,b);}
 for(let f=0;f<physical.length/n;f++){const offset=n*f,points=[];for(let x=0;x<n;x++)if(physical[offset+x]===1)points.push(x);
  const shifts=new Set;for(const x of points)for(const v of L)shifts.add(sub(v,x));for(const w of shifts){let common=0;for(const v of L)common+=physical[offset+sub(v,w)]===1;
   if(common<2)continue;const off=points.map(x=>add(x,w)).filter(x=>!members.has(x));if(!off.length)throw Error('fragment has no external point');
   for(let j=1;j<off.length;j++)unite(off[0],off[j]);witnesses.push([f,w,off[0]]);
  }
 }
 let changed=true;while(changed){changed=false;for(let i=0;i<n;i++){const Q=blocks[i].slice();if(Q.length>24)return {kind:'pencil capacity',claimed_outside_members:Q.slice(0,25)};
  for(let j=1;j<Q.length;j++)for(let k=0;k<j;k++){const s=D[sub(Q[j],Q[k])];if(s<0)continue;const v=sub(s,add(Q[j],Q[k]));if(!members.has(v)&&unite(Q[j],v))changed=true;}
 }}
 for(const [f,w,u]of witnesses)for(const v of blocks[owner[u]])if(physical[n*f+sub(v,w)]===2)return {kind:'known plane exterior occurs in its pencil block',fragment:f,translation:w,point:sub(v,w),positive_external_point:sub(u,w)};
 return null;
}
