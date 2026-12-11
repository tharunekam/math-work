function audit(){
 let totals={fields:0,bases:0,graphs:0,oddOrders:0,vertices:0,edges:0,wedges:0,repairEdges:0,zeroLabelBases:0};
 for(const [Q,poly] of [[8,11],[16,19],[32,37]]){
  totals.fields++;
  const mul=(a,b)=>{let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&Q)a^=poly}return c};
  const inv=a=>{for(let b=1;b<Q;b++)if(mul(a,b)===1)return b;throw Error("inverse")};
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const orbits=[];for(let w=2;w<Q;w++){let v=inv(w);if(w<v)orbits.push([w^1,v^1])}
  assert(orbits.length===(Q-2)/2,"orbits");
  for(let k=4;k<=Q-2;k+=2){
   if(Q===32&&![4,8,14,20,26,30].includes(k))continue;
   let t=k/2;
   for(let l=k+1;l<=Q;l++){
    if(Q===32&&l!==k+1&&l!==Q&&l!==k+2&&l!==Math.floor((k+1+Q)/2))continue;
    totals.bases++;if(l===Q)totals.zeroLabelBases++;
    let labels=Array(l).fill(-1);labels[0]=1;
    let pairs=[];let left=Array.from({length:t},(_,j)=>j+1),right=Array.from({length:t},(_,j)=>l-t+j);
    if(t%2){pairs.push([left.shift(),right.pop()])}
    for(let arr of [left,right])for(let j=0;j<arr.length;j+=2)pairs.push([arr[j],arr[j+1]]);
    let mate=Array(l).fill(-1);pairs.forEach(([a,b],i)=>{labels[a]=orbits[i][0];labels[b]=orbits[i][1];mate[a]=b;mate[b]=a});
    let used=new Set(labels.filter(a=>a>=0));let spare=Array.from({length:Q},(_,i)=>i).filter(i=>!used.has(i)&&i!==0);
    for(let i=1;i<l;i++)if(labels[i]<0)labels[i]=spare.length?spare.shift():0;
    assert(new Set(labels).size===l,"labels");
    let rs=Q===32?[0,1,2,3,15,16,17,30,31,32]:Array.from({length:Q+1},(_,i)=>i);
    for(let size of rs){
     let S=new Set(Array.from({length:size},(_,i)=>(i*5+3)%Q));
     assert(S.size===size,"subset");
     let alive=[];for(let i=0;i<l;i++)for(let x=0;x<Q;x++)if(i!==0||S.has(x))alive.push(i*Q+x);
     let adj=Array.from({length:l*Q},()=>[]);
     function edge(i,x,j,y){let a=i*Q+x,b=j*Q+y;assert(a!==b,"loop");adj[a].push(b);adj[b].push(a);totals.edges++}
     for(let i=0;i<l;i++)for(let j=i+1;j<l;j++){
      if(Math.min(j-i,l-j+i)>t)continue;
      for(let x=0;x<Q;x++){
       let y=x^mul(labels[i],labels[j]);if(i===0&&!S.has(x))continue;
       if(mate[i]===j&&S.has(x^mul(labels[i],1))){assert(S.has(y^mul(labels[j],1)),"repair closure");totals.repairEdges++;continue}
       edge(i,x,j,y)
      }
     }
     for(let i=1;i<l;i++)if(mate[i]>=0){
      let shift=mul(labels[i],labels[i]);assert(shift!==0,"shift");
      for(let x=0;x<Q;x++){let y=x^shift;if(x<y)edge(i,x,i,y)}
     }
     assert(alive.length===(l-1)*Q+size,"order");
     let seen=new Set;
     for(let v of alive){
      let ns=adj[v];assert(ns.length===k,"degree");assert(new Set(ns).size===k,"simple");
      for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){
       let a=Math.min(ns[i],ns[j]),b=Math.max(ns[i],ns[j]),code=a*l*Q+b;
       assert(!seen.has(code),"C4");seen.add(code);totals.wedges++;
      }
     }
     totals.graphs++;totals.vertices+=alive.length;if(alive.length%2)totals.oddOrders++;
    }
   }
  }
 }
 return totals
}
console.log(JSON.stringify(audit(), null, 2));
