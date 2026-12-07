// Exact signed independent denominators for a four-site weighted rational table.
// No floating-point or square roots. Tests the positive common square scale.
function run(){
 let tables=0,entries=0,negativeDenominators=0,relations=0;
 const pts=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)pts.push([BigInt(x),BigInt(y)]);
 for(let a=1n;a<=4n;a++)for(let h=1n;h<=3n;h++)for(let p of pts)for(let q of pts){
   const P=[[0n,0n],[h,0n],p,q];
   const D=P.map(([x,y])=>P.map(([u,v])=>((x-u)**2n+a*(y-v)**2n)));
   let N=[],B=[],S=[];
   for(let i=0;i<4;i++)for(let j=0;j<4;j++){
     const k=BigInt(1+(i*5+j*3)%7)*((i+j)%2?-1n:1n);
     const n=k*D[i][j],b=k*h*h;
     if(b<0n)negativeDenominators++;
     N.push(n);B.push(b);S.push(D[i][j]);
   }
   let T=B.reduce((a,b)=>a*b,1n),d=T*T;
   if(d<=0n)throw Error("scale sign");
   const E=N.map((n,e)=>T*(T/B[e])*n);
   for(let i=0;i<E.length;i++){
     if(E[i]*h*h!==d*S[i])throw Error("scale");
     entries++;
   }
   for(let i=0;i<E.length;i++)for(let j=0;j<E.length;j++){
     if((E[i]<E[j])!==(S[i]<S[j])||(E[i]===E[j])!==(S[i]===S[j]))throw Error("profile");
     relations++;
   }
   tables++;
 }
 return {tables,entries,negativeDenominators,relations,failures:0};
}
if(typeof console!=="undefined")console.log(JSON.stringify(run()));
