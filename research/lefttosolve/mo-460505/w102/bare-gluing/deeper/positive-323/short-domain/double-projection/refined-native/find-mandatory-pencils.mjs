// Bounded physical pencil-capacity search for two fixed vector hosts in V=F_3^7.
export function testTwoHosts({N,add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts}) {
  const F=flags.length/N,T=Int16Array.from(native),hosts=[];
  for(const table of [primary,secondary,...additionalHosts]){
    const host=new Set([0]);
    for(const[d,t]of table){
      if(T[d]>=0&&T[d]!==t)throw Error('mismatched actual host signs');
      T[d]=T[opp[d]]=t;host.add(d);host.add(opp[d]);
    }
    if(host.size!==27)throw Error('invalid full host');
    hosts.push(host);
  }
  for(const[d,t]of extra){if(T[d]>=0&&T[d]!==t)throw Error('conflicting positive antecedent');T[d]=T[opp[d]]=t;}
  const X=Array.from({length:F},()=>[]),pairs=Array.from({length:N},()=>[]);
  for(let f=0;f<F;f++){
    for(let x=0;x<N;x++)if(flags[N*f+x]===1)X[f].push(x);
    for(const x of X[f])for(const y of X[f])if(x!==y)pairs[sub(y,x)].push(f*N+x);
  }
  const lineTypes=new Map();
  for(let d=1;d<N;d++)if(rep[d]===d&&T[d]>=0){
    const t=T[d],least=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d;
    lineTypes.set(least*N+t,[least,t]);
  }
  let best=0,work=0;
  for(const[d,t]of lineTypes.values()){
    work++;const L=[0,d,sub(t,d)],on=new Set(L),pa=new Int16Array(N).fill(-1),events=[];
    let overflow=-1;
    function root(x){let r=x;while(pa[r]>=0)r=pa[r];while(x!==r){const y=pa[x];pa[x]=r;x=y;}return r;}
    function link(x,y,rule,data){
      if(on.has(x)||on.has(y))throw Error('off-line pencil endpoints');
      let i=root(x),j=root(y);if(i===j)return;
      if(pa[i]>pa[j])[i,j]=[j,i];pa[i]+=pa[j];pa[j]=i;
      events.push([x,y,rule,...data]);best=Math.max(best,-pa[i]);
      if(-pa[i]>24)overflow=i;
    }
    function result(){
      const r=root(overflow),points=[];for(let i=0;i<N;i++)if(root(i)===r)points.push(i);
      return {reason:'capacity',pencil:[d,t],line:L,points,events:events.filter(([x])=>root(x)===r),examined_pencils:work};
    }
    for(const l of L)for(let x=0;x<N;x++)if(!on.has(x)){
      const s=T[sub(x,l)];if(s<0)continue;
      const z=sub(s,add(x,l));if(on.has(z))throw Error('degenerate incidence line intersecting pencil twice');
      link(x,z,0,[l]);if(overflow>=0)return result();
    }
    const seen=new Set();
    for(let j=1;j<L.length;j++)for(let k=0;k<j;k++){
      const a=L[k],b=L[j];
      for(const cell of pairs[sub(b,a)]){
        const f=cell/N|0,w=sub(a,cell%N),key=f*N+w;
        if(seen.has(key))continue;seen.add(key);
        const off=X[f].map(z=>add(z,w)).filter(z=>!on.has(z));
        for(let n=1;n<off.length;n++){link(off[0],off[n],1,[f,w,a,b]);if(overflow>=0)return result();}
      }
    }
    for(let h=0;h<hosts.length;h++)if(L.every(z=>hosts[h].has(z))){
      const off=[...hosts[h]].filter(z=>!on.has(z));
      for(let j=1;j<off.length;j++){link(off[0],off[j],2,[h]);if(overflow>=0)return result();}
    }
    for(;;){
      const available=new Map();
      for(let x=0;x<N;x++)if(!on.has(x)&&pa[root(x)] < -1){const i=root(x);if(!available.has(i))available.set(i,[]);available.get(i).push(x);}
      const prev=events.length;
      for(const pts of available.values())for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++){
        const x=pts[i],y=pts[j],s=T[sub(x,y)];
        if(s<0)continue;const z=sub(s,add(x,y));if(on.has(z))continue;
        link(x,z,3,[y]);if(overflow>=0)return result();
      }
      if(prev===events.length)break;
    }
  }
  return {reason:'bounded',examined_pencils:work,max_pencil_component:best};
}
