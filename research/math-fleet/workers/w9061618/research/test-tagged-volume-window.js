function check(v,msg){if(!v)throw Error(msg);}
const L=x=>Math.max(0,Math.floor(5*x/12)-1),D=x=>Math.max(0,Math.floor(5*x/12)-8);
const req=(X,Y)=>Math.max(0,2*(L(X)+L(Y))-X-D(X)),qbits=(X,Y)=>Math.max(0,L(X)+L(Y)-Y-1);
const counts={active_rows:0,nonempty_residue_window_checks:0,hard_residue_window_checks:0,
 obstruction_checks:0,positive_prime_certificates:0,first_bad:[]};
for(let X=24;X<=4096;X++)for(let Y=12;Y<=X;Y++){
 if(X<Y||Y+1>L(X)+L(Y))continue;counts.active_rows++;
 const Q=qbits(X,Y),S=req(X,Y);
 for(let j=Math.max(0,Math.ceil((X-227)/288));j<=16&&j<Q;j++){
   check(S<=2*j,'failure inside window');counts.nonempty_residue_window_checks++;
   if(S)counts.hard_residue_window_checks++;
 }
}
for(let j=0;j<20000;j++){
 const X=288*j+228,Y=204*j+156;
 check(qbits(X,Y)===j+1&&req(X,Y)===2*j+1&&5*X%12===0&&5*Y%12===0,'sharp row');
 counts.obstruction_checks++;
 if(j<12)counts.first_bad.push({j,X,Y,required:req(X,Y),available:2*j});
}
function mp(a,n,m){let r=1n;while(n){if(n&1n)r=r*a%m;n>>=1n;if(n)a=a*a%m;}return r;}
const certs=[{"j":0,"X":228,"Y":156,"t":12,"k":4125,"a":7},{"j":1,"X":516,"Y":360,"t":12,"k":4291,"a":3},{"j":2,"X":804,"Y":564,"t":12,"k":4153,"a":3},{"j":3,"X":1092,"Y":768,"t":12,"k":5937,"a":5},{"j":4,"X":1380,"Y":972,"t":12,"k":5203,"a":3},{"j":5,"X":1668,"Y":1176,"t":12,"k":5365,"a":3},{"j":6,"X":1956,"Y":1380,"t":12,"k":4221,"a":5},{"j":7,"X":2244,"Y":1584,"t":12,"k":4641,"a":5},{"j":8,"X":2532,"Y":1788,"t":12,"k":4443,"a":7}];
for(const {j,X,Y,t,k,a} of certs){
 const n=BigInt(Y-t),K=BigInt(k),p=K*(1n<<n)+1n,H=1n<<BigInt(Y),strength=1n<<BigInt(j+1);
 check(K%2n===1n&&K>0n&&K<(1n<<n)&&p>H&&p<=2n*H,'Proth size');
 check(mp(BigInt(a),(p-1n)/2n,p)===p-1n,'invalid prime witness');
 check(strength*p<=(1n<<BigInt(L(X)+L(Y)))&&req(X,Y)===2*j+1,'prime row');
 counts.positive_prime_certificates++;
}
counts.proth_certificates=certs;
console.log(JSON.stringify(counts));