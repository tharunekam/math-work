function graphTest(){
let graphs=0,pairs=0,classes=0,isolated=0;
for(let r=1;r<=4;r++)for(let c=1;c<=4;c++)for(let g=0;g<2**(r*c);g++){
 let R=Array(r).fill(0),C=Array(c).fill(0);
 for(let i=0;i<r;i++)for(let j=0;j<c;j++){let b=1<<(i*c+j);if(g&b){R[i]|=b;C[j]|=b}}
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 let r0=R.filter(Boolean),c0=C.filter(Boolean),a=+(r0.length<r),b=+(c0.length<c),lR=r0.map(x=>c0.filter(y=>pop(y)===1&&(x&y)).length),lC=c0.map(x=>r0.filter(y=>pop(y)===1&&(x&y)).length);
 let s=r0.filter(x=>pop(x)===1&&c0.some(y=>y===x)).length;
 let formula=r0.length*c0.length-lR.concat(lC).reduce((sum,x)=>sum+Math.max(0,x-1),0)-s*(s-1)/2+b*lR.filter(x=>x===0).length+a*lC.filter(x=>x===0).length+a*b;
 let actual=new Set();for(let x of R)for(let y of C){actual.add(x|y);pairs++}
 if(actual.size!==formula)throw Error(JSON.stringify({r,c,g,formula,actual:actual.size}));graphs++;classes+=actual.size;isolated+=a||b?1:0;
}
return {graphs,pairs,classes,isolatedGraphs:isolated};
}
console.log(JSON.stringify(graphTest(),null,2));
