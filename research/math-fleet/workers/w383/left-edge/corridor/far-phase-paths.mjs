function extendBlocks(z,target){
 let {i,S,a,b,T}=z,observations=[];
 let checkpoint=i+100000000;
 while(i<target&&b!==0){
   let u=((~b)<<1)|((~b)>>>31),c=((a^b)<<1)|((a^b)>>>31);
   c^=u&((c<<1)|(c>>>31));u&=(u<<1)|(u>>>31);
   c^=u&((c<<2)|(c>>>30));u&=(u<<2)|(u>>>30);
   c^=u&((c<<4)|(c>>>28));u&=(u<<4)|(u>>>28);
   c^=u&((c<<8)|(c>>>24));u&=(u<<8)|(u>>>24);
   c^=u&((c<<16)|(c>>>16));
   if((((c>>>1)|(c<<31))^(b|c))!==(a|0))throw Error('word equation at '+i);
   let s=(S-T)&31,ones=(b>>>s)|(b<<(32-s));
   S+=32-Math.clz32(ones&(-ones));i++;
   a=b;b=c>>>0;
   if(i===checkpoint){observations.push({i,S,a,b});checkpoint+=100000000;}
 }
 let q=a>>>0;q^=q>>>16;q^=q>>>8;q^=q>>>4;q^=q>>>2;q^=q>>>1;
 return {i,S,a,b,T,stopped_zero:b===0,predecessor_parity:q&1,observations};
}
const common={i:2600000000,S:5211751807,a:45464453,b:1696934771,T:117324};
const second=extendBlocks(common,3340408059);
if(second.b!==0||second.a!==1435820668||second.predecessor_parity!==0||second.S!==6695876609)throw Error('second zero-driver mismatch');
let bit=0,w=0;for(let k=0;k<31;k++){bit^=(second.a>>>k)&1;w|=bit<<(k+1);}w>>>=0;
const roots=[w,(~w)>>>0].map(b=>({i:second.i+1,S:second.S,T:second.T,a:0,b}));
const left=extendBlocks(roots[0],4989445007),right=extendBlocks(roots[1],7500000000);
if(!left.stopped_zero||left.a!==331531565||left.predecessor_parity!==0)throw Error('third zero-driver mismatch');
if(right.stopped_zero||right.b!==2898564986||right.S!==15033807796)throw Error('surviving trajectory mismatch');
console.log(JSON.stringify({second,roots,left,right},null,2));
