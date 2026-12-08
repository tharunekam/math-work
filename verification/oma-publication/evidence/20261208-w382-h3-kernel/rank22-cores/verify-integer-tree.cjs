function verifyCoreTree(record,leftMasks) {
 const caps=new Map([[4,3],[7,5],[12,8],[14,9],[16,10],[18,11],[20,12],[22,13],[24,14],[26,15],[29,17]]);
 const yes=new Uint8Array(90),no=new Uint8Array(90);let weight=0;
 for(let i=0;i<45;i++){yes[i]=Math.floor(record.word/2**i)%2;no[i]=1-yes[i];weight+=yes[i];}
 const out={word:record.word,weight,goal:record.goal,nodes:0,duals:0,rows:0,max_depth:0,min_margin:Infinity};
 function verify(node,depth){
   out.nodes++;out.max_depth=Math.max(out.max_depth,depth);
   if(node.d===undefined){const i=node.i;if(!Number.isInteger(i)||i<45||i>=90||yes[i]||no[i])throw Error("invalid split");yes[i]=1;verify(node.on,depth+1);yes[i]=0;no[i]=1;verify(node.off,depth+1);no[i]=0;return;}
   if(!Number.isSafeInteger(node.d)||node.d<1)throw Error("invalid denominator");
   const coeff=new Float64Array(90);let lhs=0,rhs=node.d*(weight+record.goal+1);
   for(const [a,d,k,b,w] of node.windows){
     if(![a,d,k,b,w].every(Number.isSafeInteger)||a<0||d<1||w<1||a+d*(k-1)>=90||caps.get(k)!==b)throw Error("invalid affine window");
     lhs+=w*b;for(let j=0;j<k;j++)coeff[a+j*d]+=w;
   }
   for(let j=0;j<90;j++){if(!no[j])lhs+=Math.max(0,node.d-coeff[j]);if(yes[j])rhs+=Math.max(0,coeff[j]-node.d);}
   if(!Number.isSafeInteger(lhs)||!Number.isSafeInteger(rhs)||rhs-lhs!==node.margin||lhs>=rhs)throw Error("integer dual failed");
   out.min_margin=Math.min(out.min_margin,rhs-lhs);out.duals++;out.rows+=node.windows.length;
 }
 verify(record.proof,0);
 const l=record.word>>>0,h=Math.floor(record.word/2**32);
 out.rank22_support=leftMasks.filter(w=>(((w>>>0)&l)>>>0)===l&&(Math.floor(w/2**32)&h)===h).length;
 return out;
}

module.exports = { verifyCoreTree };
