// Every minimal binary four-cycle of fourteen five-sets on at most eight points.
const pc = x => { let k=0; for(;x;x&=x-1)++k; return k; };
for(let n=6;n<=8;n++){
 const a=1<<(n-1), old=Array.from({length:a},(_,i)=>i), R=old.filter(x=>pc(x)===5), tetra=old.filter(x=>pc(x)===4), B=new Map(tetra.map((x,i)=>[x,1n<<BigInt(i)]));
 const bd=R.map(x=>{let q=0n;for(let t=x;t;t&=t-1)q^=B.get(x^(t&-t));return q});
 let checked=0,holes=0,misses=0;
 function go(start,chosen,edge){
   let Y=chosen.slice();for(let j=0;j<tetra.length;j++)if((edge>>BigInt(j))&1n)Y.push(a|tetra[j]);
   if(Y.length===14){let d=Array(n).fill(0), used=0, rows=new Map;
    for(let j=0;j<14;j++){let x=Y[j];used|=x;for(let p=x;p;p&=p-1){let b=p&-p,s=x^b;d[31-Math.clz32(b)]++;rows.set(s,(rows.get(s)||0)^(1<<j))}}
    if(used===2*a-1&&Math.max(...d)===d[n-1]){let bas=[],rk=0;for(let z of rows.values()){while(z){let p=31-Math.clz32(z);if(bas[p])z^=bas[p];else{bas[p]=z;rk++;break}}}
     if(rk===13){checked++;for(let T of Y){holes++;if(!d.some((v,i)=>v===5&&!(T>>i&1)))misses++;}}
    }
   }
   if(chosen.length===14-Math.ceil(70/n))return;
   for(let i=start;i<R.length;i++){chosen.push(R[i]);go(i+1,chosen,edge^bd[i]);chosen.pop()}
 }
 go(0,[],0n);console.log('ground',n,'marked minimal cycles',checked,'removed facets',holes,'missing five-cone',misses);if(misses)throw Error('uncovered');
}