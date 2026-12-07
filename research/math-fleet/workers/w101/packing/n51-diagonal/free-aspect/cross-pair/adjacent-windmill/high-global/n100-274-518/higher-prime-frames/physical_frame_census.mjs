/** Rebuild every accepted frame from its primitive oblong coordinates and
 * verify each unit cell independently of the contact-equation search. */
function physicalFrameCensus(raw,template,cap,frameJoins,options={}) {
 const result=frameJoins(raw,template,cap,options);
 function placed(rec,w,h,x,y) {
   if(rec[0]===w&&rec[1]===h)return rec[3].map(([k,a,b,c,d])=>[k,x+a,y+b,c,d]);
   if(rec[1]===w&&rec[0]===h)return rec[3].map(([k,a,b,c,d])=>[k,x+b,y+a,d,c]);
   throw Error('Incompatible donor dimensions');
 }
 function prefix(lengths){const t=[0];for(const a of lengths)t.push(t.at(-1)+a);return t;}
 const recovered=[];
 for(const [u,v,mask,origin]of result.rows){
   const X=prefix(origin.xx),Y=prefix(origin.yy);
   let points=template.slots.flatMap(([x,y,w,h],i)=>
     placed(raw[origin.donors[i]],X[x+w]-X[x],Y[y+h]-Y[y],X[x],Y[y]));
   if(X.at(-1)>Y.at(-1))points=points.map(([k,x,y,w,h])=>[k,y,x,h,w]);
   const cells=new Uint8Array(u*v);let actual=0n;
   for(const [k,x,y,w,h]of points){
     const bit=1n<<BigInt(k-1);
     if(actual&bit||x<0||y<0||x+w>u||y+h>v||
       Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error('Oblong fit');
     actual|=bit;
     for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*u+i]++)throw Error('Overlapping cell');
   }
   if(actual.toString(16)!==mask||cells.some(z=>z!==1))throw Error('Incomplete raw rectangle');
   recovered.push([u,v,mask,points,origin]);
 }
 return {...result,rows:recovered};
}
export {physicalFrameCensus};