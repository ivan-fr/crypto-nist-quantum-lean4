OPENQASM 2.0;
include "qelib1.inc";
// circuit: ascon_s_gidney_c1_w12_td3
// primitive: ascon_s
// n_bits: 5
// model: gidney_and
// mapping: C1_out_of_place
// width: 12
// out_perm: identity
// metrics: w=12 t=20 td=3 toff=0 toff_d=0 and=5 and_dg=0 cnot=64 x=11 meas=0 fd=39 dyn_par=39 qiskit_d=39 td_x_w=36
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[12];
creg m[1];
cx q[0],q[4];
cx q[1],q[0];
cx q[3],q[2];
x q[3];
gidney_and_td1 q[3],q[2],q[9],q[10];
x q[3];
x q[0];
gidney_and_td1 q[0],q[4],q[6],q[11];
x q[0];
x q[2];
gidney_and_td1 q[2],q[1],q[8],q[10];
x q[2];
x q[4];
gidney_and_td1 q[4],q[3],q[5],q[11];
x q[4];
x q[1];
gidney_and_td1 q[1],q[0],q[7],q[10];
x q[1];
cx q[0],q[5];
cx q[1],q[6];
cx q[2],q[7];
cx q[3],q[8];
cx q[4],q[9];
cx q[3],q[2];
cx q[1],q[0];
cx q[0],q[4];
cx q[9],q[8];
cx q[5],q[9];
cx q[7],q[6];
x q[7];
