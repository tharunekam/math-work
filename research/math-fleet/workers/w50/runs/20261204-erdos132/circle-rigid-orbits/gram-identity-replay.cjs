function verifyGram(){
 const dot=(p,q)=>p[0]*q[0]+p[1]*q[1],det=(p,q)=>p[0]*q[1]-p[1]*q[0];
 const minus=(p,q)=>[p[0]-q[0],p[1]-q[1]], norm=p=>dot(p,p),sq=(p,q)=>norm(minus(p,q));
 const half=p=>p[1]>0||(p[1]===0&&p[0]>0)?0:1, obs=[];
 for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++)if(i||j)obs.push([i,j]);
 let frames=0,collinear=0,cubics=0,gridTriples=0,flatGridTriples=0;
 for(const rr of [25,65,85,125]){
  const h=Math.floor(Math.sqrt(rr)),B=[];
  for(let i=-h;i<=h;i++)for(let j=-h;j<=h;j++)if(i*i+j*j===rr)B.push([i,j]);
  B.sort((p,q)=>half(p)-half(q)||-Math.sign(det(p,q)));
  for(const p of obs)for(const q of obs){
   if(p===q)continue;const P=norm(p),Q=norm(q),T=dot(p,q),vdet=det(p,q),G=P*Q-T*T;
   if(G!==vdet*vdet)throw Error('Gram determinant');
   frames++; if(!G)collinear++;const vals=[];
   for(const z of B){
    const x=sq(p,z),y=sq(q,z),U=rr+P-x,V=rr+Q-y;
    const left=Q*U*U-2*T*U*V+P*V*V,right=4*rr*G;
    if(!Number.isSafeInteger(left)||left!==right)throw Error('cubic');
    for(let h=0;h<2;h++)if((Q*U-T*V)*p[h]+(P*V-T*U)*q[h]!==2*G*z[h])throw Error('inverse Gram');
    if(!G && P*y-T*x!==(P-T)*rr+T*(T-P))throw Error('collinear affine equation');
    vals.push([x,y]);cubics++;
   }
   for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++)for(let k=j+1;k<B.length;k++){
    const area=det(minus(B[j],B[i]),minus(B[k],B[i]));
    const grid=det(minus(vals[j],vals[i]),minus(vals[k],vals[i]));
    if(area<=0||grid!==4*vdet*area)throw Error('cyclic orientation');
    gridTriples++;flatGridTriples+=Number(grid===0);
   }
  }
 }
 return {frames,collinear,cubics,gridTriples,flatGridTriples};
}
console.log(JSON.stringify(verifyGram(),null,2));
