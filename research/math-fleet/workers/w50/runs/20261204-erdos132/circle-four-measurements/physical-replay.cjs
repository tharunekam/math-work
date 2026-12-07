function check(){
 let seed=8472157; const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 const norm=z=>z[0]*z[0]+z[1]*z[1],dot=(u,v)=>u[0]*v[0]+u[1]*v[1],det=(u,v)=>u[0]*v[1]-u[1]*v[0];
 const dist=(u,v)=>norm([u[0]-v[0],u[1]-v[1]]),half=p=>p[1]>0||(p[1]===0&&p[0]>0)?0:1;
 const total={models:0,starts:0,short:0,actualCodes:0,mixedFibreTwo:0,maxFibre:0,maxCore:0,maxRadii:0,maxSites:0};
 const exemplars=[];
 for(const rr of [1,2,5,13,25,65,85,125,325,425,845,1105,1885,4225,32045]){
  const B0=[],lim=Math.floor(Math.sqrt(rr));
  for(let x=-lim;x<=lim;x++)for(let y=-lim;y<=lim;y++)if(x*x+y*y===rr)B0.push([x,y]);
  B0.sort((x,y)=>half(x)-half(y)||-Math.sign(det(x,y)));
  for(let t=0;t<9;t++){
   let B=[...B0];const m=t===0?B.length:2+next()%(B.length-1);
   while(B.length>m)B.splice(next()%B.length,1);
   const Q=[],seen=new Set([0,rr]);const s=t===8?0:1+next()%30;
   while(Q.length<s){const z=[Number(next()%101)-50,Number(next()%97)-48],l=norm(z);if(!seen.has(l)){seen.add(l);Q.push(z);}}
   const old=[...new Set(B.flatMap(p=>B.map(b=>dist(p,b))))].sort((a,b)=>a-b);
   const ext=[...new Set(Q.flatMap(q=>B.map(b=>dist(q,b))))].sort((a,b)=>a-b);
   const U=old.length,V=ext.length,rOld=new Map(old.map((x,i)=>[x,i])),rExt=new Map(ext.map((x,i)=>[x,i]));
   const A=[...B,...Q],Global=new Set();const counts=new Map();for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){let d=dist(A[i],A[j]);Global.add(d);counts.set(d,(counts.get(d)||0)+1);}
   const D=Global.size,R=[...counts.values()].filter(k=>k<=A.length).length,F=R+Math.floor(A.length/2);
   const images=new Map(),normalized=new Set();let low=0;
   for(const p of B)for(const q of Q){
    const x=B.map(b=>rOld.get(dist(p,b))),y=B.map(b=>rExt.get(dist(q,b)));
    let good=0,vx=0,vy=0;
    for(let i=0;i<m;i++){
     const j=(i+1)%m,dx=x[j]-x[i],dy=y[j]-y[i];vx+=Math.abs(dx);vy+=Math.abs(dy);
     const quad=[x[i],y[i],dx,dy].join(','),a=B[i],b=B[j];
     const triple=[p,b,q].flatMap(z=>[dot(a,z),det(a,z)]).join(',');
     if(normalized.has(triple))throw Error('normalization is not injective');normalized.add(triple);
     const hit=1+(images.get(quad)||0);if(hit>8)throw Error('four-measurement fibre');images.set(quad,hit);
     if(m*Math.abs(dx)<=8*U&&m*Math.abs(dy)<=8*V)good++;
    }
    if(vx>2*(U-1)||vy>2*(V-1)||2*good<m)throw Error('separate-rank TV');
    low+=good;
   }
   if(m>2*U||(s&&m>2*V))throw Error('pinned size');
   if(BigInt(m)**4n*BigInt(s)>5184n*BigInt(U)**2n*BigInt(V)**2n)throw Error('mixed product');
   if(A.length>=3&&(D>=F||BigInt(m)**4n*BigInt(s)>5184n*BigInt(F)**4n))throw Error('canonical product');
   let max=0,two=0;for(const h of images.values()){max=Math.max(max,h);two+=Number(h>=2);}
   total.models++;total.starts+=m*m*s;total.short+=low;total.actualCodes+=images.size;total.mixedFibreTwo+=two;
   total.maxFibre=Math.max(total.maxFibre,max);total.maxCore=Math.max(total.maxCore,m);
   total.maxRadii=Math.max(total.maxRadii,s);total.maxSites=Math.max(total.maxSites,A.length);
   if(t===0)exemplars.push({rr,m,s,U,V,D,R,F,maxFibre:max});
  }
 }
 return {total,exemplars};
}
console.log(JSON.stringify(check(),null,2));
