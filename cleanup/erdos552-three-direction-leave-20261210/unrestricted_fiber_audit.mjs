// Exact audit of unrestricted cyclic-base polarity lifts, prime fields.
function audit() {
 const C={bases:0,extendedBases:0,graphs:0,vertices:0,edges:0,wedges:0};
 const check=(x,m)=>{if(!x)throw Error(m)};
 for(const q of [7,11,13,17,19,23,29,31]) {
  const mod=x=>((x%q)+q)%q;
  const squares=new Set(Array.from({length:q-1},(_,i)=>mod((i+1)**2)));
  const lambda=Array.from({length:q-1},(_,i)=>i+1).find(a=>!squares.has(a));
  const orbits=[]; for(let a=1;a<q;a++){const b=Array.from({length:q-1},(_,i)=>i+1).find(b=>mod(a*b)===lambda);if(a<b)orbits.push([a,b]);}
  const S0=[],fixed=[];for(let x=0;x<q;x++){const y=mod(-lambda-x);if(x<y)S0.push([x,y]);if(x===y)fixed.push(x);}
  for(let k=4;k<=q-3;k+=2)for(let l=k+2;l<=q;l++){
   C.bases++;if(l>=2*k)C.extendedBases++;
   const t=k/2,n=Math.floor(l/2),odd=l%2, mate=Array(l).fill(-1),label=Array(l).fill(-1);label[0]=0;
   const pair=(a,b)=>{check(a!==b&&mate[a]===-1&&mate[b]===-1,"matching overlap");mate[a]=b;mate[b]=a;};
   const consecutive=(a,b)=>{check((b-a+1)%2===0,"length");for(let i=a;i<=b;i+=2)pair(i,i+1);};
   if(t%2){pair(1,l-1);consecutive(2,t);consecutive(l-t,l-2);}else{consecutive(1,t);consecutive(l-t,l-1);}
   if(odd)consecutive(t+1,l-t-1);
   else {pair(0,n);if((n-t-1)%2){pair(n-1,n+1);consecutive(t+1,n-2);consecutive(n+2,l-t-1);}else{consecutive(t+1,n-1);consecutive(n+1,l-t-1);}}
   const base=(a,b)=>a!==b&&(Math.min(Math.abs(a-b),l-Math.abs(a-b))<=t||(!odd&&Math.abs(a-b)===n)||(odd&&a!==0&&b!==0&&Math.abs(a-b)===n));
   let j=0;for(let a=1;a<l;a++)if(a<mate[a]&&base(a,0)){check(base(mate[a],0),"neighbor pairing");[label[a],label[mate[a]]]=orbits[j++];}
   check(j===t,"orbit count");const used=new Set(label);let next=1;for(let a=1;a<l;a++)if(label[a]<0){while(used.has(next))next++;label[a]=next;used.add(next);}
   check(new Set(label).size===l,"labels");
   for(let a=0;a<l;a++){check(Array.from({length:l},(_,b)=>b).filter(b=>base(a,b)).length===((odd&&a===0)?k:k+1),"base degree");if(a||!odd)check(mate[mate[a]]===a&&base(a,mate[a]),"matching edge");}
   for(let r=0;r<=q;r++){
    const S=new Set(S0.slice(0,Math.floor(r/2)).flat());if(r%2)S.add(fixed[0]);check(S.size===r,"size");
    const adj=Array.from({length:l*q},()=>new Set()),alive=i=>i>=q||S.has(i);
    for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)if(base(a,b))for(let x=0;x<q;x++){const i=a*q+x,j=b*q+mod(label[a]*label[b]-x);if(alive(i)&&alive(j)){adj[i].add(j);adj[j].add(i);}}
    for(let a=0;a<l;a++)if(mate[a]>a)for(let x=0;x<q;x++){
     const b=mate[a],i=a*q+x,j=b*q+mod(label[a]*label[b]-x);
     if(alive(i)&&adj[i].size===k+1){check(alive(j)&&adj[j].size===k+1&&adj[i].has(j),"repair");adj[i].delete(j);adj[j].delete(i);}
    }
    const seen=new Set();let v=0;for(let i=0;i<adj.length;i++)if(alive(i)){v++;check(adj[i].size===k,"degree");C.edges+=adj[i].size;const A=[...adj[i]];for(let a=0;a<A.length;a++)for(let b=a+1;b<A.length;b++){const h=Math.min(A[a],A[b])*adj.length+Math.max(A[a],A[b]);check(!seen.has(h),"C4");seen.add(h);C.wedges++;}}
    check(v===(l-1)*q+r,"order");C.vertices+=v;C.graphs++;
   }
  }
 }
 C.edges/=2;return C;
}
console.log(JSON.stringify(audit(),null,2));
