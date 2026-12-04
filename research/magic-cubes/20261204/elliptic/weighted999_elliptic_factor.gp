default(parisizemax,160000000);
D=48795542208/222039806521;X0=-195182168832/222039806521;Y0=31987039374694656/104627599270566931; d=-9522229578330112/8048276866966687; f=x*(d^2*x^2+2*d*Y0*x+X0^3); b=poldisc(f); E=ellinit([0,0,0,0,16*b]); M=ellminimalmodel(E,&v);print("elliptic complement to genus2 quotient",M[1..5]," tors ",elltors(M)," rank ",ellrank(M,0)[1..3]);
