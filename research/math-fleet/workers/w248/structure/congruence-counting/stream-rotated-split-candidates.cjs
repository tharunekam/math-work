'use strict';
function primitiveRowScan(radius,visit){
 if(radius<1||radius>34)throw Error('supported radius 1..34');
 const H=radius<=32?16000:radius===33?20000:28000,W=2*H+1,U=(H+1)*W,seen=new Uint8Array(Math.ceil(U/8));
 let a=0,b=1;for(let i=0;i<=radius;i++)[a,b]=[b,a+b];const expected=2*a,queue=new Int32Array(expected);let used=0,end=0,begin=0,height=0;
 function add(x,y){if(x<0||!x&&y<0){x=-x;y=-y;}const norm=Math.max(x,Math.abs(y));if(norm>H)throw Error('row window exceeded');height=Math.max(height,norm);
 const k=x*W+y+H,byte=k>>>3,bit=1<<(k&7);if(seen[byte]&bit)return;seen[byte]|=bit;if(used>=expected)throw Error('row count exceeded');queue[used++]=k;visit(x,y);}
 add(0,1);end=used;const sizes=[end];for(let d=1;d<=radius;d++){for(let i=begin;i<end;i++){const k=queue[i],x=Math.floor(k/W),y=k-x*W-H;add(y,-x);add(x,y+x);add(x,y-x);}begin=end;end=used;sizes.push(end);}
 if(used!==expected)throw Error('incomplete row census');return {radius,count:used,height,sizes};
}
function rotatedCandidates(radius,minN){
 const info=primitiveRowScan(radius,()=>{}),H=info.height,pairs=new Map();let tuples=0;
 primitiveRowScan(radius,(c,d)=>{if(c<minN-1)return;for(const offset of [-1,1]){const total=c+offset;
  for(let z=1;z*minN<=total;z++){if(total%z)continue;const n=total/z,t=(d%n+n)%n,k=Math.min(t,n-t);if(k<24||200*k>93*n)continue;
   for(const a0 of [d,-d,d+1,d-1,-d+1,-d-1])for(let a=a0+n*Math.ceil((-H-a0)/n);a<=H;a+=n){
    if((a*d-1)%c)continue;tuples++;let v=pairs.get(n);if(!v)pairs.set(n,v=new Set());v.add(k);
   }
  }
 }});
 return {radius,minN,H,rowCount:info.count,matrices:tuples,byLevel:[...pairs].sort((a,b)=>a[0]-b[0]).map(([n,v])=>[n,[...v].sort((a,b)=>a-b)])};
}
module.exports={primitiveRowScan,rotatedCandidates};
