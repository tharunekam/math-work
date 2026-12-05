export function testGeneratedPencils(g,fragments) {
 const {N,D,add,sub,rep}=g,registered=Array.from({length:N},()=>[]),keys=new Set;
 for(let f=0;f<fragments.length;f++){
   const P=fragments[f].P;
   for(let j=1;j<P.length;j++)for(let i=0;i<j;i++){const a=P[i],b=P[j];registered[sub(b,a)].push(f*N+a);registered[sub(a,b)].push(f*N+b);}
 }
 let largest=0,tested=0;
 for(let d=1;d<N;d++)if(rep[d]===d&&D[d]>=0){
  const t=D[d],arms=[d,rep[add(d,t)],rep[sub(d,t)]],key=N*Math.min(...arms)+t;
  if(keys.has(key))continue;keys.add(key);tested++;
  const L=[0,d,sub(t,d)],on=new Set(L),par=Int16Array.from({length:N},(_,i)=>i),members=Array.from({length:N},(_,i)=>[i]),events=[];
  const root=x=>{let a=x;while(par[a]!==a)a=par[a];while(par[x]!==x){const z=par[x];par[x]=a;x=z;}return a;};
  let contradiction=null;
  function merge(a,b,why){let x=root(a),y=root(b);if(x===y)return false;if(on.has(a)||on.has(b))throw Error('off-line label contains a line point');
    if(members[x].length<members[y].length)[x,y]=[y,x];
    for(const u of members[y])members[x].push(u);members[y]=[];par[y]=x;events.push([a,b,why]);largest=Math.max(largest,members[x].length);
    if(members[x].length>=25)contradiction={line:L,signed_total:t,events:events.slice(),outside:members[x].slice(0,25)};
    return true;
  }
  for(const l of L)for(let x=0;x<N&&!contradiction;x++)if(!on.has(x)){const q=D[sub(l,x)];if(q<0)continue;const z=sub(q,add(l,x));merge(x,z,['signed',l]);}
  const owners=new Set;
  for(let i=1;i<3&&!contradiction;i++)for(let j=0;j<i&&!contradiction;j++){
    const a=L[j],b=L[i];for(const code of registered[sub(b,a)]){
      if(contradiction)break;const f=code/N|0,w=sub(a,code%N),oc=f*N+w;if(owners.has(oc))continue;owners.add(oc);
      const P=fragments[f].P.map(v=>add(v,w)).filter(v=>!on.has(v));if(!P.length)throw Error('noncollinear source lies in a line');
      for(let k=1;k<P.length&&!contradiction;k++)merge(P[0],P[k],['fragment',f,w,a,b]);
    }
  }
  let changed=true;while(changed&&!contradiction){changed=false;
    for(let j=0;j<N&&!contradiction;j++)if(par[j]===j&&members[j].length>1){const A=members[j].slice();
      for(let k=1;k<A.length&&!contradiction;k++)for(let i=0;i<k&&!contradiction;i++){
        const a=A[i],b=A[k],q=D[sub(a,b)];if(q<0)continue;const z=sub(q,add(a,b));if(!on.has(z)&&merge(a,z,['join in class',a,b]))changed=true;
      }
    }
  }
  if(contradiction)return{witness:contradiction,tested,largest};
 }
 return {witness:null,tested,largest};
}
