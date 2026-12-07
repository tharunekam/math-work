function audit(){
 const rows={brackets:0,accepted:0,dualAgreement:0,safeEndpointExtensions:0,exactNumerators:0};
 for(let d=2;d<=1024;d*=2)for(let l=1;l<3*d;l++)for(const cap of [1,3,7,17,37]){
  rows.brackets++;
  let x=l,y=d,a0=0,a1=1,b0=1,b1=0,q,n=0,z=[],accepted=false;
  while(y){q=Math.floor(x/y);const r=x-q*y,A=q*a1+a0,B=q*b1+b0;
   if(d*A-l*B!==(n%2?1:-1)*r)throw Error('remainder');rows.exactNumerators++;
   z.push(q);if(B>cap){accepted=n%2?r>B:y-r>B+b1;break;} [a0,a1]=[a1,A];[b0,b1]=[b1,B];[x,y]=[y,r];n++;}
  if(!accepted)continue;rows.accepted++;
  const path=(L,D)=>{let w=[];while(D&&w.length<z.length){const c=Math.floor(L/D);w.push(c);[L,D]=[D,L-c*D];}return w.toString()};
  if(path(2*l+1,2*d)!==z.toString()||path(11*l+10,11*d)!==z.toString())throw Error('interior'); 
  if(path(l+1,d)===z.toString())rows.dualAgreement++;else rows.safeEndpointExtensions++;
 }return rows
}

console.log(JSON.stringify(audit(),null,2));
