function parityTable(N){const mask=(1n<<64n)-1n;let prod=1n;const roots=[],cuts=[100,1000,10000,100000,1000000].filter(n=>n<=N),summary=[];
let highest=0,where=null,settled=0,tests=0;
function vBig(n){return (n&-n).toString(2).length-1;}
function vInt(n){return 31-Math.clz32(n&-n);}
for(let n=1;n<=N+2;n++){prod=(prod*BigInt(n/(2**vInt(n))))&mask;
  if(n>=3&&(n&(n+1))===0)roots.push([n,prod,vInt(n+1)]);
  if(n<3)continue;const d=n-2;let worst=0;
  for(const [r,u,v] of roots){if(r>d||(r<31&&d>2**r-1))continue;
    const z=(prod-u)&mask;if(!z)throw Error('64 bits insufficient for '+d+','+r);
    const mx=vBig(z)-Math.min(v,vInt(d+3));tests++;
    if(mx>worst)worst=mx;if(mx>highest){highest=mx;where=[d,r];}
  }
  if(!worst)settled++;if(cuts.includes(d))summary.push({through:d,max_minimum_exponent:highest,first_maximizer:where,uniform_all_minima_sizes:settled,examined:tests});
}return summary;}
module.exports={parityTable};
