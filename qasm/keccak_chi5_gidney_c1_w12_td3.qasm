OPENQASM 2.0;
include "qelib1.inc";
// circuit: keccak_chi5_gidney_c1_w12_td3
// primitive: keccak_chi5
// n_bits: 5
// model: gidney_and
// mapping: C1_out_of_place
// width: 12
// out_perm: identity
// metrics: w=12 t=20 td=3 toff=0 toff_d=0 and=5 and_dg=0 cnot=55 x=10 meas=0 fd=37 dyn_par=37 qiskit_d=37 td_x_w=36
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[12];
creg m[1];
x q[1];
gidney_and_td1 q[1],q[2],q[5],q[10];
x q[1];
x q[4];
gidney_and_td1 q[4],q[0],q[8],q[11];
x q[4];
x q[2];
gidney_and_td1 q[2],q[3],q[6],q[10];
x q[2];
x q[0];
gidney_and_td1 q[0],q[1],q[9],q[11];
x q[0];
x q[3];
gidney_and_td1 q[3],q[4],q[7],q[10];
x q[3];
cx q[0],q[5];
cx q[1],q[6];
cx q[2],q[7];
cx q[3],q[8];
cx q[4],q[9];
