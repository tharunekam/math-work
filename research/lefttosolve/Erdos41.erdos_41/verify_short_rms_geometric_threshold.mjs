import {A,B,J,D,K0,H,Q,maxFourth,testCost,signal,calibration as base} from "./rms_geometric_values.mjs";
const calibration={...base};
const R=65536n,emin=2250n,Kmin=B**(4n*J),divisor=Kmin>>emin;
const cubeDiv=divisor**3n,down=R-1n,up=R+1n;
const gapK=(A**4n-B**4n)*B**(4n*(J-1n));
const gapT=(A**12n-B**12n)*B**(12n*(J-1n));
if(divisor<1n||gapK<R*divisor||gapT<R*cubeDiv||H<R*cubeDiv)throw Error('width budget failed');
const localL=2n*down**6n*(H*signal)**2n;
const localU=3n*D**2n*testCost*(R**4n*up**2n*8n*H**2n*Q
                  +R**5n*up*16n*divisor*H*K0**3n*maxFourth);
if(localL<=localU)throw Error('compression separation failed');
const left=Kmin/divisor,right=K0/divisor;
if(left!==(1n<<emin)||right>1n<<2990n)throw Error('unexpected rank bounds');
calibration.shortened_shell={rounding_denominator:Number(R),lower_power_of_two:Number(emin),
  upper_power_of_two:2990,smallest_upper_power_of_two:right.toString(2).length,
  lower_margin_ppm:Number(1000000n*(localL-localU)/localU),
  comparison_bits:[localL.toString(2).length,localU.toString(2).length]};

const budgetQ=up*(D**2n*Q)/(R*divisor)+1n;
const budgetC=up*testCost/(R*cubeDiv)+1n;
const boundS=down**2n*signal/(R**2n*divisor**2n);
const Hc=H/cubeDiv,Nc=K0/divisor;
const leftC=2n*(Hc*boundS)**2n;
const rightC=3n*(8n*Hc**2n*budgetQ+16n*Hc*Nc**3n*(D**2n*maxFourth))*budgetC;
if(leftC<=rightC)throw Error('integer surrogate budgets insufficient');
calibration.shortened_shell.rounded_budget_margin_ppm=Number(1000000n*(leftC-rightC)/rightC);
calibration.shortened_shell.rounded_budget_bits=[leftC.toString(2).length,rightC.toString(2).length];
console.log(JSON.stringify(calibration,null,2));

