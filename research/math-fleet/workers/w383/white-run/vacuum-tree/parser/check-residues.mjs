function checkRunParser(bound) {
 let cases=0,unique=0,split=0,double=0;
 for(let n=2;n<=bound;n++)for(let z=1;z<(1<<n)-1;z++){
    const x=Array.from({length:n},(_,i)=>(z>>i)&1);
    let h=x.indexOf(0),len=0,twos=0,bad=false;
    for(let j=1;j<=n;j++){let b=x[(h+j)%n];if(b){len++;continue;}
      if(len%3===1)bad=true;if(len%3===2)twos++;len=0;
    }
    let ans=bad?'1':twos%2?'2':'1,1';
    const f=[0,1,2,3].map(s=>{for(let j=n-1;j>=0;j--)s=((x[j]^((s>>1)|(s&1)))<<1)|(s>>1);return s});
    let cyc=[],done=0;
    for(let i=0;i<4;i++){if(done&(1<<i))continue;let used=0,p=[],s=i;while(!((used|done)&(1<<s))){used|=1<<s;p.push(s);s=f[s]}
      if(used&(1<<s))cyc.push(p.length-p.indexOf(s));done|=used;
    }
    if(cyc.sort().join(',')!==ans)throw Error(JSON.stringify({n,z,ans,cyc}));
    cases++;if(ans==='1')unique++;else if(ans==='2')double++;else split++;
 }
 return {maxLength:bound,nonconstantBinaryWords:cases,oneFixed:unique,twoFixed:split,oneSwap:double};
}
console.log(JSON.stringify(checkRunParser(20),null,2));
