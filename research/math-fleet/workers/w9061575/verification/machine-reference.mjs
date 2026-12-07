export function machineReference(x,a,limit=Infinity){
 const M=1n<<32n,Q=1n<<42n,X=1n<<29n,A=2048n,cap=200000;
 const least=new Uint32Array(cap+1),pi=new Uint32Array(cap+1),pr=[];
 for(let n=2;n<=cap;n++){if(!least[n]){least[n]=n;pr.push(n);}for(const p of pr){if(p>least[n]||p*n>cap)break;least[p*n]=p;}pi[n]=pr.length;}
 const w=[0];for(let n=1;n<=2310;n++)w[n]=w[n-1]+Number([2,3,5,7,11].every(p=>n%p));
 const job=(i,n,s)=>1n+BigInt(n)+X*(BigInt(i)+A*BigInt(s));
 let word=M*job(a,x,0),steps=0,maxBits=0;
 while(word>=M&&steps<limit){const st=word/M,tail=st/Q,raw=st%Q-1n,acc=word%M,n=Number(raw%X),hi=raw/X,i=Number(hi%A),sign=Number(hi/A),p=pr[i+4];
 let v;if(i===0)v=Math.floor(n/2310)*480+w[n%2310];else if(n===0)v=0;else if(n<=p)v=1;else if(n<cap&&n<=p*p)v=pi[n]+1-i-5;
 if(v!==undefined)word=(acc+(sign?M-BigInt(v)%M:BigInt(v)))%M+M*tail;
 else word=acc+M*(job(i-1,Math.floor(n/p),1-sign)+Q*(job(i-1,n,sign)+Q*tail));
 steps++;if(steps%16===0)maxBits=Math.max(maxBits,word.toString(2).length);
 }return {steps,word:word.toString(),maxBits};
}
