function audit(){
 const N=([a,b])=>a*a+b*b, gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)}, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], ck=(x,msg)=>{if(!x)throw Error(msg)};
 // Greedy mutually coprime primitive factors, deliberately including composite norms.
 const fs=[], ns=[];for(let a=1;a<=121&&fs.length<40;a+=2)for(let b=2;b<=300&&fs.length<40;b+=2){if(gcd(a,b)!==1)continue;const n=a*a+b*b;if(ns.every(m=>gcd(m,n)===1)){fs.push([a,b]);ns.push(n)}}
 ck(fs.length===40,"factor census");
 const contexts=Array.from({length:12},(_,i)=>fs.slice(2*i,2*i+2)),rows=Array.from({length:8},(_,i)=>fs.slice(24+2*i,26+2*i));
 const coefficients=(u,w,c,e)=>{let [x,y]=mul([u[0],-u[1]],w);return [N(w)-c*e,2*x,-2*y,N(u)-c*(1-e)]};
 const choices=([u,w],c)=>[[u,w],[w,u]].flatMap(([a,b])=>[0,1].map(e=>coefficients(a,b,c,e)));
 let nonproportional=0,discriminants=0,pointIdentities=0,actualIncidences=0,maxCommon=0;
 const cvals=[1,4,13,25,...ns.slice(0,24)];
 for(const c of cvals){const eqs=contexts.map(r=>choices(r,c));for(let i=0;i<contexts.length;i++)for(let j=i+1;j<contexts.length;j++)for(const a of eqs[i])for(const b of eqs[j]){
   let different=false;for(let k=0;k<4;k++)for(let h=k+1;h<4;h++)if(BigInt(a[k])*BigInt(b[h])!==BigInt(a[h])*BigInt(b[k]))different=true;
   ck(different,"proportional");nonproportional++;
 }
 const incidences=rows.map(([P,V])=>contexts.map(([u,w])=>{let yes=false;const [X,Y]=mul([P[0],-P[1]],V),np=N(P),nv=N(V);
   for(const [a,b] of [[u,w],[w,u]])for(const e of [0,1]){const co=coefficients(a,b,c,e),[A,B,C,D]=co;ck(BigInt(B)**2n+BigInt(C)**2n-4n*BigInt(A)*BigInt(D)===4n*BigInt(c)*BigInt(e?N(a):N(b)),"discriminant");discriminants++;
     const left=BigInt(N(add(mul(a,P),mul(b,V)))-c*(e?nv:np)),right=BigInt(A)*BigInt(nv)+BigInt(B)*BigInt(X)+BigInt(C)*BigInt(Y)+BigInt(D)*BigInt(np);
     ck(left===right,"normalized coordinate identity");pointIdentities++;if(left===0n)yes=true;
   }
   return yes
 }));
 actualIncidences+=incidences.flat().filter(Boolean).length;
 for(let i=0;i<contexts.length;i++)for(let j=i+1;j<contexts.length;j++){let common=incidences.filter(row=>row[i]&&row[j]).length;maxCommon=Math.max(maxCommon,common);ck(common<=32,"common incidence")}
 }
 return {contexts,rows,norms:ns,cvals,nonproportional,discriminants,pointIdentities,actualIncidences,maxCommon};
}
console.log(JSON.stringify(audit(),null,2));
