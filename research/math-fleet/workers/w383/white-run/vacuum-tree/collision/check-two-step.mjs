function twoDepth(p){
 const mask=2**p-1;
 
 function roots(w){const n=w.length;function inv(s,b){return ((b^((s>>>1)|(s&1)))<<1)|(s>>>1)}
 let f=[0,1,2,3];for(let i=n-1;i>=0;i--)for(let a=0;a<4;a++)f[a]=inv(f[a],w[i]);let z=[];
 for(let i=0;i<4;i++){let s=i,U=[];while(!U.includes(s)){U.push(s);s=f[s];}let c=U.slice(U.indexOf(s));if(Math.min(...c)!==i)continue;let x=new Uint8Array(n*c.length),q=i;for(let j=x.length-1;j>=0;j--){x[j]=q>>>1;q=inv(q,w[j%n]);}z.push(x);}return z;
 }
 function pattern(w){let n=w.length,s=w.findIndex((b,i)=>b===1&&w[(i+n-1)%n]===0);if(s<0)return false;let i=0;while(i<n){let h=0;while(i<n&&w[(s+i)%n]===1){i++;h++;}if(h!==3)return false;let g=0;while(i<n&&w[(s+i)%n]===0){i++;g++;}if(g%3===0)return false;}return true;}
 let sizes=[0,0,0,0];
 // A single representative per primitive orbit, with repetitions allowed.
 for(let a=1;a<mask;a++){let b=a,q=0;do{b=((b<<1)&mask)|(b>>>(p-1));q++;if(b<a)break;}while(b!==a);if(b!==a)continue;
 let w=Uint8Array.from(a.toString(2).padStart(p,'0').slice(0,q),Number);
 let copies=roots(w).flatMap(x=>roots(x)).reduce((s,z)=>s+z.length/q,0);let pred=pattern(w);
 if((copies===3)!==pred||copies>3)throw Error(JSON.stringify({p,q,a,copies,pred}));
 sizes[copies]+=q;
 }
 return sizes.slice(1);
}

let J=[0,0,0,3],sigma=[5,0,0,3,4],out=[];
for(let p=1;p<=20;p++){
 if(p>=4)J[p]=J[p-1]+2*J[p-3]+1;
 if(p>=5)sigma[p]=sigma[p-3]+sigma[p-4]+sigma[p-5];
 let three=sigma[p]-(p%3===0?3:0),two=4*J[p]-(p%3===0?6:0)-2*three,one=2**p-2-two-three;
 let actual=twoDepth(p),predicted=[one,two,three];
 if(actual.some((x,i)=>x!==predicted[i]))throw Error('formula '+p);out.push({p,one,two,three});
}console.log(JSON.stringify(out,null,2));
