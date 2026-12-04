// Count exact rational points over finite fields by enumerating elements.
// Load with require and call findFactors(5,4).
function findFactors(p,dim=4){
 const zz=d=>new Array(d).fill(0), mod=a=>(a%p+p)%p;
 const digits=(a,k)=>Array.from({length:k},(_,i)=>Math.floor(a/p**i)%p), integer=xs=>xs.reduceRight((a,x)=>a*p+mod(x),0);
 function gf(k){
 const size=p**k, rows=Array.from({length:size},(_,a)=>digits(a,k));let f;
 for(let h=1;h<size;h++){const a=rows[h];if(!a[0])continue;let bad=false;for(let i=1;i<=Math.floor(k/2)&&!bad;i++)for(let j=0;j<p**i&&!bad;j++){const b=digits(j,i).concat(1),c=a.concat(1);for(let t=k;t>=i;t--){const q=c[t];for(let d=0;d<=i;d++)c[t-i+d]=mod(c[t-i+d]-q*b[d]);}if(c.slice(0,i).every(v=>!v))bad=true;}if(!bad){f=a;break;}}
 if(!f)throw Error("irreducible");const mul=(x,y)=>{const a=rows[x],b=rows[y],c=zz(2*k-1);for(let i=0;i<k;i++)for(let j=0;j<k;j++)c[i+j]+=a[i]*b[j];for(let t=2*k-2;t>=k;t--){const z=mod(c[t]);for(let j=0;j<k;j++)c[t-k+j]-=z*f[j];}return integer(c.slice(0,k));};const linear=(x,a,b)=>integer(rows[x].map((z,i)=>a*z+(i?0:b)));
 const residue=new Uint8Array(size);for(let x=0;x<size;x++)residue[mul(x,x)]=1;const leg=x=>x?(residue[x]?1:-1):0;
 let trace=0,E=0;for(let x=0;x<size;x++){const x2=mul(x,x),fs=[linear(x,-1,0),linear(x2,3,1),linear(x2,1,-1),linear(x2,9,-1)];if(dim===4)fs.push(linear(x2,-3,1));const z=fs.reduce(mul);trace-=leg(z);E-=leg(mul(x,linear(x2,1,-1)));}
 return {k,modulus:f.concat(1),trace,E,count:size+1-trace};}
 const ext=Array.from({length:dim},(_,i)=>gf(i+1)),co=[1];for(let i=1;i<=dim;i++){const v=-Array.from({length:i},(_,j)=>co[i-j-1]*ext[j].trace).reduce((a,b)=>a+b,0);if(v%i)throw Error("Newton");co.push(v/i);}
 for(let i=dim-1;i>=0;i--)co.push(p**(dim-i)*co[i]);
 function mult(a){let d=co.slice(),m=0;while(d.length>=3){let q=[],g=[1,-a,p];for(let j=0;j<d.length-2;j++){q[j]=d[j];for(let k=0;k<=2;k++)d[j+k]-=q[j]*g[k];}if(d.some(z=>z))break;m++;d=q;}return m;}
 return {p,dim,ext,co,plus:mult(ext[0].E),minus:mult(-ext[0].E)};
}
module.exports=findFactors;
