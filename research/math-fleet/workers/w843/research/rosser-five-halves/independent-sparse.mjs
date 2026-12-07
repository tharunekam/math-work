function sparse(stop){
 const Q=1n<<96n,ceil=(n,d)=>n/d+BigInt(n%d!==0n);let states=new Map([[0,Q]]),error=0n,ratio=Q,transitions=0,cuts=0;const history=[];
 for(let j=511;j>=3;j--){const next=new Map(states),den=125n*BigInt(j);ratio=ceil(ratio*den,den-139n);
  for(const [key,init] of states){let wt=init;const start=key>>1,parity=key&1;
   for(let mult=1;;mult++){transitions++;const tot=start+mult*(j+1),par=(parity+mult)&1;wt=ceil(wt*139n,den*BigInt(mult));
    if(par===stop&&5*tot+12*(j+1)>6145){error+=ceil(ratio*wt,Q);cuts++;break;}
    if(tot>1229)throw Error('bad retained divisor');const k=2*tot+par;next.set(k,(next.get(k)||0n)+wt);
   }
  }states=next;if(j%32===0||j===3)history.push({j,ratio:String(ratio),loss:String(error)});
 }return{stop,numerator:String(error),transitions,first_discarded:cuts,history};
}
console.log(JSON.stringify([sparse(0),sparse(1)]));
