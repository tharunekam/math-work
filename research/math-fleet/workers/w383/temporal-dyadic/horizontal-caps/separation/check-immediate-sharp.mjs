// The four entries are initial cells at -h-2, -h-3, -h-4, -h-5, in order.
const settings=["0100","1101","0110","1110","0101","1100","0111","1111"];
function bothCaps(h){
  const origin=h+6, width=3*h+20, capMask=(1n<<BigInt(width))-1n;
  let row=((1n<<BigInt(2*h+1))-1n)<<BigInt(origin-h);
  const bits=settings[h%8];
  for(let j=0;j<4;j++)if(bits[j]==="1")row|=1n<<BigInt(origin-h-2-j);
  if(h%2===0)row|=1n<<BigInt(origin+h+3);
  const bit = (i) => Number((row>>BigInt(origin+i))&1n);
  function cap(k){for(let j=-k;j<=k-2;j++)if(!bit(j))return false;return !!(bit(k-1)||bit(k));}
  if(!cap(h)||cap(h+1))throw Error("initial cap");
  for(let t=0;t<h+1;t++)row=((row<<1n)^(row|(row>>1n)))&capMask;
  if(!cap(4)||cap(5))throw Error("return cap");
}
for(let h=2;h<=1000;h++)bothCaps(h);
console.log(JSON.stringify({heightsChecked:999,largest:1000,settings}));
