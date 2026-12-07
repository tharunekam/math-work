'use strict';
function inv(d,bits){let y=1n;for(let i=1;i<bits;i*=2)y=BigInt.asUintN(Math.min(bits,2*i),y*(2n-d*y));return y;}function ones(w){let n=0;while(w){w&=w-1n;n++;}return n;}
function run(){let phases=[];for(let v=1;v<=21;v++){let stream=D=>BigInt.asUintN(126,-BigInt(v)*inv(BigInt(D),126))>>42n,a=stream(21),b=stream(7);
 if(((a^(a>>6n))&((1n<<78n)-1n))||((b^(b>>6n))&((1n<<78n)-1n)))throw Error('period');
 if((ones(b)<ones(a))!==[9,15,18].includes(v))throw Error('class');phases.push([v,ones(a),ones(b)]);}
 let fixtures=0,positions=0,badIntervals=0,localSeven=0,progressions=0;
 for(let d=1;d<=18;d++)for(let w=1;w<2**d;w+=2){let starts=[];for(let i=0;i<d;i++)if(Math.floor(w/2**i)%2)starts.push(i);
 let V=0,good=0,bcount=0,oldGap=0,lastBad=false,allowed=true,lost=0;for(let idx=0;idx<starts.length;idx++){
 let j=starts[idx],n=starts[idx+1]??d,gap=n-j;V=(V+2**j)%21;let bad=[9,15,18].includes(V),outside=bad?Math.min(gap,j):0;
 if(bad){if(lastBad||!idx)throw Error('overlap');bcount++;badIntervals++;if(outside>7*oldGap)allowed=false;}
 good+=gap-outside;lost+=outside;let actual=0;for(let i=j;i<n;i++){let a=w%2**(i+1),p=Math.floor(Math.log2(a));if(![9,15,18].includes(a%21)||i>=2*p)actual++;}
 if(actual!==gap-outside||good*2**bcount<n)throw Error('length');oldGap=gap;lastBad=bad;}
 if(good+lost!==d||2*bcount>starts.length||allowed&&8*good<d)throw Error('charge');
 let ap=starts.length>=2&&starts.every((v,i)=>v===i*starts[1]);if(ap&&4*good<d)throw Error('progression');fixtures++;positions+=d;localSeven+=allowed?1:0;progressions+=ap?1:0;}
 return {phaseWordLength:84,phases,badResidues:[9,15,18],maximumWidthExhausted:18,fixtures,positions,badIntervals,localSevenGapFixtures:localSeven,progressionsIncludingArbitraryLastTail:progressions};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
