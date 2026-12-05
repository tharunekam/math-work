function independentReplay(rows) {
 const pc = new Uint8Array(65536);
 for(let i=1;i<pc.length;i++) pc[i]=pc[i>>>1]+(i&1);
 function count(n){ let total=0; while(n){ total+=pc[Number(n&65535n)]; n>>=16n; } return total; }
 function gcd(a,b){a=a<0n?-a:a; return b===0n?a:gcd(b,a%b);}
 function witness(a,k,maxBlocks) {
   const B=2n**BigInt(k), X=2n**BigInt(a), p=B-1n, z=B+1n;
   // Combine independent rational evaluation of -16/3+6X/p-X^2/(pz)-3X^2/p^2.
   const terms=[[-16n,3n],[6n*X,p],[-X*X,p*z],[-3n*X*X,p*p]];
   let num=0n,den=1n;
   for(const [u,v] of terms){ num=num*v+u*den; den*=v; const g=gcd(num,den);num/=g;den/=g; }
   const span=2*k,maxSpan=span*maxBlocks;
   let inverse=1n;
   for(let bits=1;bits<maxSpan;){bits=Math.min(2*bits,maxSpan);
      inverse=(inverse*(2n-den*inverse))&((1n<<BigInt(bits))-1n);}
   const mask=(1n<<BigInt(maxSpan))-1n, expansion=(num*inverse)&mask;
   if(((expansion*den-num)&mask)!==0n) throw Error('bad modular quotient');
   let fullBits=0, pop=0, prefixes=0;
   for(let b=0;b<=maxBlocks;b++){
     const N=b*span, Bn=1n<<BigInt(N), low=expansion&(Bn-1n);
     const state=(num-den*low)/Bn;
     const required=Math.ceil((N-a)/k);
     if(state<0n && -den<state && pop>=required+2*k+4) {
       return {b,prefixes,margin:pop-required};
     }
     if(b===maxBlocks)break;
     const d=(expansion>>BigInt(N))&((1n<<BigInt(span))-1n);
     for(let q=prefixes+1;a+q*k<=N+span;q++){
       if(a+q*k<N)throw Error('prefix out of order');
       const nbit=a+q*k-N;
       const c=pop+count(d&((1n<<BigInt(nbit))-1n));
       if(c<q)throw Error('missing forced ones');
       prefixes++;
     }
     pop+=count(d);
   }
   throw Error('no finite certificate at advertised depth');
 }
 const output=[];
 for(const row of rows){
   let prefixes=0, latest=0, margin=Infinity;
   for(let a=2;a<row.cutoff_a;a++) {
      const r=witness(a,row.k,row.latest_stopping_block);prefixes+=r.prefixes;latest=Math.max(latest,r.b);margin=Math.min(margin,r.margin);
   }
   if(prefixes!==row.checked_prefixes||latest!==row.latest_stopping_block||margin!==row.minimum_final_margin)throw Error('mismatch at k='+row.k);
   output.push({k:row.k,pairs:row.cutoff_a-2,prefixes,latest,minimum_margin:margin});
 }
 return output;
}
const fs=require("node:fs");
const receipt=JSON.parse(fs.readFileSync(process.argv[2]||__dirname+"/universal-run-bank.json", "utf8"));
const rows=Array.isArray(receipt)?receipt:Object.values(receipt).find(v=>Array.isArray(v)&&v[0]?.k===3);
console.log(JSON.stringify(independentReplay(rows), null, 2));
